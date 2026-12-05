import PDELibNextR22.Bubble.SmoothWeakApproximation
import PDELibNextR21.Bubble.WeakFourierEquation

/-!
# Equivalence of smooth and C² compact physical weak tests

Original private PDELib R22 proofs, 2026; implementation: smooth_tests_r22.
This bridge passes the actual Cartesian PDE pairings through actual compact
smooth mollifications. Coefficients are assumed continuous only inside the
open domain. No density or desired integral convergence is assumed. Pinned
Mathlib, DifferentialGeometry and inherited PDELib authors are acknowledged.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open PDELib.External.DifferentialGeometry.Analysis
open PDELibNextR14.PhysicalWeakGeometry
open PDELibNextR15.WeakRemovableBasic
open scoped Topology ContDiff
namespace PDELibNextR22.SmoothWeakEquation
open SmoothWeakApproximation

/-- The physical weak equation tested against actual compact smooth functions. -/
def SmoothWeakOn (Ω : Set ℂ) (u V F : ℂ → ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x : ℂ, u x*adjoint V φ x) = ∫ x : ℂ, F x*φ x

/-- The same physical weak equation with the compact C² test class. -/
def C2WeakOn (Ω : Set ℂ) (u V F : ℂ → ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x : ℂ, u x*adjoint V φ x) = ∫ x : ℂ, F x*φ x

theorem pairing_integrable {Ω : Set ℂ} (ho : IsOpen Ω) {g q : ℂ → ℝ}
    (hg : ContinuousOn g Ω) (hq : Continuous q) (hc : HasCompactSupport q)
    (hs : tsupport q ⊆ Ω) : Integrable (fun x => g x*q x) := by
  apply (continuous_mul_on_support hq ?_).integrable_of_hasCompactSupport hc.mul_left
  intro x hx
  exact hg.continuousAt (ho.mem_nhds (hs hx))

theorem adjoint_pairing_eq {Ω : Set ℂ} (ho : IsOpen Ω) {u V q : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω)
    (hq : ContDiff ℝ 2 q) (hc : HasCompactSupport q) (hs : tsupport q ⊆ Ω) :
    (∫ x : ℂ, u x*adjoint V q x) =
      (∫ x : ℂ, u x*Laplacian.laplacian q x) + ∫ x : ℂ, (u x*V x)*q x := by
  have hd : Continuous (Laplacian.laplacian q) := laplacian_continuous hq
  have hdc : HasCompactSupport (Laplacian.laplacian q) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset q)
  have hdI := pairing_integrable ho hu hd hdc ((tsupport_laplacian_subset q).trans hs)
  have hVI := pairing_integrable ho (hu.mul hV) hq.continuous hc hs
  simp only [PDELibNextR15.WeakRemovableBasic.adjoint,mul_add,← mul_assoc]
  exact integral_add hdI hVI

/-- C∞ tests suffice for the actual weak equation on every open planar domain.
The proof constructs mollifications, controls their supports strictly inside
the domain, and passes the actual Laplacian and zeroth-order pairings to limits. -/
theorem c2_of_smooth {Ω : Set ℂ} (ho : IsOpen Ω) {u V F : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω) (hF : ContinuousOn F Ω)
    (hw : SmoothWeakOn Ω u V F) : C2WeakOn Ω u V F := by
  intro φ hφ hc hs
  obtain ⟨K,hK,hKΩ,hsK,hsn⟩ := eventually_support hc ho hs
  have hd : Continuous (Laplacian.laplacian φ) := laplacian_continuous hφ
  have hds : tsupport (Laplacian.laplacian φ) ⊆ K :=
    (tsupport_laplacian_subset φ).trans hsK
  have hdn : ∀ᶠ n in atTop, tsupport (Laplacian.laplacian (smooth φ n)) ⊆ K :=
    hsn.mono fun n hn => (tsupport_laplacian_subset (smooth φ n)).trans hn
  have hΔ := pairing_tendsto hK (hu.mono hKΩ) hd
    (fun n => laplacian_continuous ((smooth_contDiff hφ.continuous n).of_le (by simp)))
    hds hdn (laplacian_smooth_uniform hφ hc)
  have hUV := pairing_tendsto hK ((hu.mul hV).mono hKΩ) hφ.continuous
    (fun n => (smooth_contDiff hφ.continuous n).continuous)
    hsK hsn (smooth_uniform hφ.continuous hc)
  have hR := pairing_tendsto hK (hF.mono hKΩ) hφ.continuous
    (fun n => (smooth_contDiff hφ.continuous n).continuous)
    hsK hsn (smooth_uniform hφ.continuous hc)
  have hL : Tendsto (fun n => ∫ x : ℂ, u x*adjoint V (smooth φ n) x) atTop
      (𝓝 (∫ x : ℂ, u x*adjoint V φ x)) := by
    rw [adjoint_pairing_eq ho hu hV hφ hc hs]
    apply (hΔ.add hUV).congr'
    filter_upwards [hsn] with n hn
    exact (adjoint_pairing_eq ho hu hV
      ((smooth_contDiff hφ.continuous n).of_le (by simp)) (smooth_compact hc n)
      (hn.trans hKΩ)).symm
  have he : ∀ᶠ n in atTop, (∫ x : ℂ, u x*adjoint V (smooth φ n) x) =
      ∫ x : ℂ, F x*smooth φ n x := by
    filter_upwards [hsn] with n hn
    exact hw (smooth φ n) (smooth_contDiff hφ.continuous n) (smooth_compact hc n)
      (hn.trans hKΩ)
  exact tendsto_nhds_unique hL (hR.congr' (he.mono fun _ h => h.symm))

theorem smooth_iff_c2 {Ω : Set ℂ} (ho : IsOpen Ω) {u V F : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω) (hF : ContinuousOn F Ω) :
    SmoothWeakOn Ω u V F ↔ C2WeakOn Ω u V F := by
  refine ⟨c2_of_smooth ho hu hV hF,?_⟩
  intro hw φ hφ hc hs
  exact hw φ (hφ.of_le (by simp)) hc hs

/-- The C∞ formulation of the existing physical weak disk equation. -/
def SmoothDiskEquation (δ : ℝ) (ξ : ℂ) (T : ℝ) (u F : ℂ → ℝ) : Prop :=
  SmoothWeakOn (ball ξ (δ*Real.exp T)) u
    (fun y => Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ y)) F

/-- Exact compatibility with the R21 weak Fourier, inverse, and uniqueness
interfaces. Only actual local coefficient continuity is used. -/
theorem smoothWeakEquation_iff {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u F : ℂ → ℝ}
    (hu : ContinuousOn u (ball ξ (δ*Real.exp T)))
    (hF : ContinuousOn F (ball ξ (δ*Real.exp T))) :
    SmoothDiskEquation δ ξ T u F ↔
      PDELibNextR21.WeakFourierEquation.WeakEquation δ ξ T u F := by
  exact smooth_iff_c2 isOpen_ball hu
    ((Real.continuous_exp.comp
      (PDELibNextR7.MovingProjection.wholeBubble_continuous (sq_pos_of_pos hδ) ξ)).continuousOn)
    hF

end PDELibNextR22.SmoothWeakEquation
