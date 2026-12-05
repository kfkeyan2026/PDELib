import PDELibNextR13.Bubble.AngularWeak
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Compact-test gluing of the actual cylinder weak equation

Original private PDELib R13 proofs, 2026. A finite smooth partition is constructed
from the compact support of the actual joint test. Mathlib's smooth partitions
of unity are reused with their original authorship. No decomposition or weak
identity is assumed. Cartesian pullback and center removability remain separate.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff Manifold
namespace PDELibNextR13.AngularGlobal
open PDELibNextR12 GeneralWeakTest
open PDELibNextR11 HighWeakSeries HighWeakTensor PhysicalWeakSource
open PDELibNextR8 FourierSource
open PDELibNextR10.HighHalfSeries
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR9.LocalHighMode (coefficients)

def chart (a : ℝ) : Set (ℝ × ℝ) := {z | z.2∈Ioo a (a+2*Real.pi)}

theorem chart_open (a : ℝ) : IsOpen (chart a) := isOpen_Ioo.preimage continuous_snd

/-- Every compact joint C² test is a finite sum of actual C² compact chart
pieces; each piece has support inside the original test support. -/
theorem exists_chart_decomposition {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hs : HasCompactSupport Φ) :
    ∃ (s : Finset ℝ) (Ψ : s → ℝ × ℝ → ℝ),
      (∀i, ContDiff ℝ 2 (Ψ i)) ∧ (∀i, HasCompactSupport (Ψ i)) ∧
      (∀i, tsupport (Ψ i) ⊆ tsupport Φ) ∧
      (∀i, tsupport (Ψ i) ⊆ chart i.val) ∧
      Φ=(fun z => ∑i, Ψ i z) := by
  classical
  obtain ⟨s, hscover⟩ := hs.isCompact.elim_finite_subcover chart chart_open (by
    intro z _
    exact mem_iUnion.mpr ⟨z.2-Real.pi,AngularChart.chart_covers z.2⟩)
  have hcover : tsupport Φ ⊆ ⋃i : s, chart i.val := by
    intro z hz
    obtain ⟨a,ha,hz⟩ := mem_iUnion₂.mp (hscover hz)
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,hz⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,ℝ × ℝ)) (isClosed_tsupport Φ) (fun i : s => chart i.val)
    (fun i => chart_open i.val) hcover
  refine ⟨s,fun i z => ρ i z*Φ z,?_,?_,?_,?_,?_⟩
  · intro i
    exact ((ρ i).contMDiff.contDiff.of_le (by simp)).mul hΦ
  · intro i
    exact hs.mul_left
  · intro i
    exact tsupport_mul_subset_right
  · intro i
    exact (tsupport_mul_subset_left (f:=fun z => ρ i z) (g:=Φ)).trans (hρ i)
  · funext z
    rw [←Finset.sum_mul]
    by_cases hz : Φ z=0
    · simp [hz]
    · have H := ρ.sum_eq_one (subset_tsupport Φ hz)
      rw [finsum_eq_sum_of_fintype] at H
      rw [H,one_mul]

private theorem first_sum {ι : Type*} [Fintype ι]
    (b : Bool) (Ψ : ι → ℝ × ℝ → ℝ) (hd : ∀i, Differentiable ℝ (Ψ i)) :
    first b (fun z => ∑i, Ψ i z)=fun z => ∑i, first b (Ψ i) z := by
  funext z
  unfold first
  rw [fderiv_fun_sum (fun i _ => (hd i) z)]
  simp only [sum_apply]

/-- The genuine second-order adjoint commutes with the constructed finite sum. -/
theorem test_sum {ι : Type*} [Fintype ι] (Ψ : ι → ℝ × ℝ → ℝ)
    (hΨ : ∀i, ContDiff ℝ 2 (Ψ i)) :
    test (fun z => ∑i, Ψ i z)=fun z => ∑i, test (Ψ i) z := by
  have hD (i : ι) := (hΨ i).differentiable (by norm_num)
  have hD₁ (b : Bool) (i : ι) :=
    (first_contDiff b (hΨ i) (m:=1) (by norm_num)).differentiable (by norm_num)
  have H (b : Bool) : second b (fun z => ∑i, Ψ i z)=fun z => ∑i, second b (Ψ i) z := by
    unfold second
    rw [first_sum b Ψ hD]
    exact first_sum b _ (hD₁ b)
  funext z
  simp only [test,H true,H false]
  simp only [Finset.mul_sum,Finset.sum_add_distrib]

/-- The actual high inverse satisfies the original high-source weak PDE for
EVERY compact joint C² test inside the radial cylinder, with no angular strip
hypothesis. The partition of unity is obtained from compactness, not supplied. -/
theorem physical_high_weak (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hs : HasCompactSupport Φ)
    (hsub : tsupport Φ ⊆ cylinder T) :
    (∫z : ℝ × ℝ,
      (series T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) z+
       series T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) z)*
       test Φ z ∂cylinderMeasure)=
    (∫z : ℝ × ℝ, highSource δ ξ (LocalFourierSource.physicalData D (δ^2) ξ S) z.1 z.2*Φ z
      ∂cylinderMeasure) := by
  classical
  obtain ⟨s,Ψ,hΨ,hsc,hsubΦ,hchart,hEq⟩ := exists_chart_decomposition hΦ hs
  have hrad (i : s) := (hsubΦ i).trans hsub
  have H (i : s) := AngularWeak.physical_high_weak D hδ ξ S hball hr
    (hΨ i) (hsc i) (hrad i) (hchart i)
  have LI (i : s) := GeneralWeakPhysical.physical_inverse_integrable D hδ ξ S hball hr
    (hΨ i) (hsc i) (hrad i)
  have RI (i : s) := GeneralWeakPhysical.physical_source_integrable D hδ ξ S hball hr
    (hΨ i).continuous (hsc i) (hrad i)
  rw [hEq,test_sum Ψ hΨ]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => LI i), integral_finsetSum _ (fun i _ => RI i)]
  exact Finset.sum_congr rfl (fun i _ => H i)

end PDELibNextR13.AngularGlobal
