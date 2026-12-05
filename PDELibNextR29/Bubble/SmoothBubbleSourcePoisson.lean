import PDELibNextR25.Bubble.DomainPoissonOperator
import PDELibNextR25.Bubble.DomainPoissonWellPosed

/-!
# Recovering an actual smooth zero-boundary field from its Laplacian source

Original private PDELib R29 proofs by OpenAI Codex /physical_sources_r29.
The original weak PDE is derived by the inherited DifferentialGeometry
integration-by-parts theorem, then R25 actual weak uniqueness identifies the
Poisson response. No inverse identity or weak PDE is supplied as a hypothesis.
All inherited PDELib, Mathlib and DifferentialGeometry author/license notices
remain in force. Personal research use only; no external publication or sending.
-/
noncomputable section
open Set Metric MeasureTheory InnerProductSpace
open scoped ContDiff
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR29.SmoothBubbleSourcePoisson
open PDELibNextR7.MovingProjection
open PDELibNextR14.PhysicalWeakGeometry
open PDELibNextR25.DomainPoissonOperator

/-- Actual spatial smoothness of the Cartesian Laplacian of a smooth field. -/
theorem laplacian_smooth {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (Laplacian.laplacian u) := by
  have h1 := hu.fderiv_right (m:=∞) (by simp)
  have h2 := h1.fderiv_right (m:=∞) (by simp)
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact (h2.clm_apply contDiff_const |>.clm_apply contDiff_const).add
    (h2.clm_apply contDiff_const |>.clm_apply contDiff_const)

/-- The actual classical Laplacian source, restricted to the original closure. -/
def laplaceSource (D : Domain) {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) :
    C(closure D.region,ℝ) :=
  ⟨fun x => -Laplacian.laplacian u x,
    (laplacian_continuous hu).neg.comp continuous_subtype_val⟩

@[simp] theorem laplaceSource_apply (D : Domain) {u : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u) (x : closure D.region) :
    laplaceSource D hu x = -Laplacian.laplacian u x := rfl

/-- A genuine weak Poisson statement derived from the actual derivatives and
zero trace. In particular, the response is not an assumed solver output. -/
theorem isSolution (D : Domain) {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hz : ∀ x ∈ frontier D.region, u x = 0) :
    PDELibNextR25.DomainPoissonWellPosed.IsSolution D (laplaceSource D hu) u := by
  refine ⟨hu.continuous.continuousOn,hz,?_⟩
  intro φ hφ hc hs
  have hp := integral_smul_laplacian_eq_integral_laplacian_smul (μ:=volume)
    (hφ.of_le (by simp) : ContDiff ℝ 2 φ) hc (fun x _ => hu.contDiffAt (x:=x))
  simp only [PDELibNextR15.WeakRemovableBasic.adjoint,zero_mul,add_zero]
  calc
    _ = ∫ x : ℂ, φ x * Laplacian.laplacian u x := by
      simpa only [smul_eq_mul,mul_comm] using hp.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : φ x=0
      · simp [hx]
      · have hxc : x∈closure D.region := subset_closure (hs (subset_tsupport φ hx))
        rw [show PDELibNextR25.DomainPoissonData.source D (laplaceSource D hu) x=
          -Laplacian.laplacian u x from
          PDELibNextR25.DomainPoissonData.source_apply D (laplaceSource D hu) ⟨x,hxc⟩]
        ring

/-- The actual Dirichlet Poisson operator returns the original smooth field. -/
theorem poisson_laplaceSource (D : Domain) {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hz : ∀ x ∈ frontier D.region, u x = 0) :
    poisson D (laplaceSource D hu) =
      (⟨fun x => u x,hu.continuous.comp continuous_subtype_val⟩ : C(closure D.region,ℝ)) := by
  ext x
  exact (PDELibNextR25.DomainPoissonWellPosed.identify D (laplaceSource D hu)
    (isSolution D hu hz) x.property).symm

/-- Compact support strictly inside the original domain gives the true zero
boundary trace used by the Poisson identity. -/
theorem boundary_zero_of_tsupport (D : Domain) {u : ℂ → ℝ}
    (hs : tsupport u ⊆ D.region) : ∀ x ∈ frontier D.region, u x=0 := by
  intro x hx
  apply image_eq_zero_of_notMem_tsupport
  intro ht
  exact (D.isOpen.frontier_eq ▸ hx).2 (hs ht)

/-- A compact interior smooth field has its actual Poisson response identity. -/
theorem poisson_laplaceSource_of_tsupport (D : Domain) {u : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u) (hs : tsupport u ⊆ D.region) :
    poisson D (laplaceSource D hu) =
      (⟨fun x => u x,hu.continuous.comp continuous_subtype_val⟩ : C(closure D.region,ℝ)) :=
  poisson_laplaceSource D hu (boundary_zero_of_tsupport D hs)

end PDELibNextR29.SmoothBubbleSourcePoisson
