import PDELibNextR25.Bubble.WeakHarmonicMaximum
import PDELibNextR24.Bubble.GeneralDomainContinuousBounds

/-!
# Identification of arbitrary continuous weak Poisson candidates on the original domain

Original private PDELib R25 proofs by OpenAI Codex /weak_identification_r25.
Actual zero trace gives a continuous compact zero extension across the original
boundary. The proved weak maximum principle identifies it without supplying
classical derivatives or weak uniqueness. Differences identify arbitrary
same-source, same-trace weak candidates and the actual R24 continuous-source
Poisson construction. Inherited authors and private research scope retained.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open PDELib.External.DifferentialGeometry.Analysis
open scoped Topology
namespace PDELibNextR25.GeneralDomainWeakIdentification
open PDELibNextR7.MovingProjection
open PDELibNextR22.SmoothWeakEquation
open PDELibNextR25.WeakHarmonicMollifier

/-- Ambient zero extension across the original boundary, not an inner interface. -/
def zeroExtension (D : Domain) (u : ℂ → ℝ) : ℂ → ℝ :=
  (closure D.region).indicator u

theorem zeroExtension_continuous (D : Domain) {u : ℂ → ℝ}
    (hu : ContinuousOn u (closure D.region))
    (hb : ∀x∈frontier D.region,u x=0) : Continuous (zeroExtension D u) := by
  apply continuous_indicator
  · intro x hx
    exact hb x (frontier_closure_subset hx)
  · simpa only [closure_closure] using hu

theorem zeroExtension_compact (D : Domain) (u : ℂ → ℝ) :
    HasCompactSupport (zeroExtension D u) :=
  D.compact.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal Set.support_indicator_subset isClosed_closure)

theorem zeroExtension_on (D : Domain) (u : ℂ → ℝ) {x : ℂ}
    (hx : x∈closure D.region) : zeroExtension D u x=u x :=
  Set.indicator_of_mem hx _

theorem zeroExtension_off (D : Domain) {u : ℂ → ℝ}
    (hb : ∀x∈frontier D.region,u x=0) {x : ℂ} (hx : x∉D.region) :
    zeroExtension D u x=0 := by
  by_cases hc : x∈closure D.region
  · rw [zeroExtension_on D u hc]
    apply hb
    rw [D.isOpen.frontier_eq]
    exact ⟨hc,hx⟩
  · exact Set.indicator_of_notMem hc _

/-- Local weak tests see exactly the original field; the extension is not
asserted to solve a source-free equation on the whole plane. -/
theorem zeroExtension_weak (D : Domain) {u : ℂ → ℝ}
    (hw : WeakOn D.region u) : WeakOn D.region (zeroExtension D u) := by
  intro φ hφ hc hs
  have H := hw φ hφ hc hs
  simp only [PDELibNextR15.WeakRemovableBasic.adjoint,zero_mul,add_zero,integral_zero] at H ⊢
  rw [← H]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x∈D.region
  · rw [zeroExtension_on D u (subset_closure hx)]
  · have hz : Laplacian.laplacian φ x=0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hs (tsupport_laplacian_subset φ h)))
    rw [hz,mul_zero,mul_zero]

/-- Genuine zero-Dirichlet uniqueness for arbitrary continuous weak candidates. -/
theorem harmonic_zero (D : Domain) {u : ℂ → ℝ}
    (hu : ContinuousOn u (closure D.region)) (hw : WeakOn D.region u)
    (hb : ∀x∈frontier D.region,u x=0) : ∀x∈closure D.region,u x=0 := by
  have H := eq_zero_of_zero_off D.isOpen (zeroExtension_continuous D hu hb)
    (zeroExtension_compact D u) (zeroExtension_weak D hw)
    (fun x hx => zeroExtension_off D hb hx)
  intro x hx
  have he := congrFun H x
  simpa only [zeroExtension_on D u hx,Pi.zero_apply] using he

/-- Same actual source gives a weak harmonic difference. Integrability of the
Laplacian pairings is proved from local continuity and compact test support. -/
theorem weak_sub {Ω : Set ℂ} {u v F : ℂ → ℝ}
    (ho : IsOpen Ω) (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω)
    (hU : SmoothWeakOn Ω u (fun _ => 0) F)
    (hV : SmoothWeakOn Ω v (fun _ => 0) F) : WeakOn Ω (u-v) := by
  intro φ hφ hc hs
  have U := hU φ hφ hc hs
  have V := hV φ hφ hc hs
  have hd : Continuous (Laplacian.laplacian φ) :=
    PDELibNextR14.PhysicalWeakGeometry.laplacian_continuous (hφ.of_le (by simp))
  have hdc : HasCompactSupport (Laplacian.laplacian φ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset φ)
  have hi := pairing_integrable ho hu hd hdc ((tsupport_laplacian_subset φ).trans hs)
  have hj := pairing_integrable ho hv hd hdc ((tsupport_laplacian_subset φ).trans hs)
  simp only [PDELibNextR15.WeakRemovableBasic.adjoint,zero_mul,add_zero] at U V
  simp only [PDELibNextR15.WeakRemovableBasic.adjoint,zero_mul,add_zero,
    Pi.sub_apply,sub_mul,integral_zero]
  rw [integral_sub hi hj,U,V,sub_self]

/-- Arbitrary continuous weak solutions with the same physical source and
actual boundary trace coincide throughout the closed original domain. -/
theorem same_source (D : Domain) {u v F : ℂ → ℝ}
    (hu : ContinuousOn u (closure D.region)) (hv : ContinuousOn v (closure D.region))
    (hU : SmoothWeakOn D.region u (fun _ => 0) F)
    (hV : SmoothWeakOn D.region v (fun _ => 0) F)
    (hb : EqOn u v (frontier D.region)) : EqOn u v (closure D.region) := by
  have H := harmonic_zero D (hu.sub hv)
    (weak_sub D.isOpen (hu.mono subset_closure) (hv.mono subset_closure) hU hV)
    (fun x hx => by change u x-v x=0; exact sub_eq_zero.mpr (hb hx))
  intro x hx
  exact sub_eq_zero.mp (H x hx)

/-- Identification with the actual continuous-source, zero-Dirichlet R24
Banach-limit construction. No assumed inverse or regularity upgrade. -/
theorem identify (D : Domain) {f u : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f)
    (hu : ContinuousOn u (closure D.region))
    (hU : SmoothWeakOn D.region u (fun _ => 0) (fun x => -f x))
    (hb : ∀x∈frontier D.region,u x=0) :
    EqOn u (PDELibNextR24.GeneralDomainContinuousPoisson.solution D hc hf) (closure D.region) := by
  apply same_source D hu (PDELibNextR24.GeneralDomainContinuousPoisson.solution D hc hf).continuous.continuousOn
    hU (PDELibNextR24.GeneralDomainContinuousPoisson.smooth_weak D hc hf)
  intro x hx
  rw [hb x hx,PDELibNextR24.GeneralDomainContinuousPoisson.boundary D hc hf hx]

end PDELibNextR25.GeneralDomainWeakIdentification
