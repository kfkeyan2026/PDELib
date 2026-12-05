import PDELibNextR21.Bubble.WeakFourierEquation

/-!
# Actual integral algebra for local continuous weak equations

Original private PDELib R21 proofs, 2026. Author: annular_test_r21 implementation
agent. Every product integrability used in subtraction is proved from the
physical compact support and closed-disk continuity. Arbitrary nonintegrable
loads are not silently subtracted. Prior authorship and personal research use
are retained.
-/
noncomputable section
open Real Set Metric MeasureTheory Filter Topology
namespace PDELibNextR21.WeakEquationAlgebra
open PDELibNextR20.ContinuousDiskExtension
open PDELibNextR21.WeakFourierEquation
open PDELibNextR15.WeakRemovableBasic

/-- An actual compact test product is integrable even when values outside the
closed disk are arbitrary and need not be measurable. -/
theorem test_product_integrable {δ T : ℝ} (ξ : ℂ) {u φ : ℂ → ℝ}
    (cu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (cφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ⊆closedBall ξ (δ*Real.exp T)) :
    Integrable (fun x => u x*φ x) := by
  let v := extension ξ (δ*Real.exp T) u cu
  have I : Integrable (fun x => v x*φ x) :=
    (v.continuous.mul cφ).integrable_of_hasCompactSupport hc.mul_left
  apply I.congr
  exact Eventually.of_forall fun x => by
    dsimp only
    by_cases hx : x∈tsupport φ
    · rw [show v x=u x from extension_agrees ξ (δ*Real.exp T) u cu (hs hx)]
    · simp only [image_eq_zero_of_notMem_tsupport hx,mul_zero]

/-- Integrability of the actual weak adjoint pairing follows from local data. -/
theorem adjoint_product_integrable {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {u φ : ℂ → ℝ} (cu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ⊆ball ξ (δ*Real.exp T)) :
    Integrable (fun x => u x*adjoint
      (fun y => Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ y)) φ x) := by
  let V := fun x => Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)
  have hV : Continuous V := Real.continuous_exp.comp
    (PDELibNextR7.MovingProjection.wholeBubble_continuous (sq_pos_of_pos hδ) ξ)
  apply test_product_integrable ξ cu
    (adjoint_continuous isOpen_univ hV.continuousOn hφ (by intro x _;trivial))
    (hc.of_isClosed_subset (isClosed_tsupport _) (adjoint_support V φ))
  intro x hx
  exact ball_subset_closedBall (hs (adjoint_support V φ hx))

/-- Actual weak equations subtract once both loads have the stated local
continuity; all four products' integrability is established, not assumed. -/
theorem sub {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u v F G : ℂ → ℝ}
    (cu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (cv : ContinuousOn v (closedBall ξ (δ*Real.exp T)))
    (cF : ContinuousOn F (closedBall ξ (δ*Real.exp T)))
    (cG : ContinuousOn G (closedBall ξ (δ*Real.exp T)))
    (hu : WeakEquation δ ξ T u F) (hv : WeakEquation δ ξ T v G) :
    WeakEquation δ ξ T (fun x => u x-v x) (fun x => F x-G x) := by
  intro φ hφ hc hs
  have Iu := adjoint_product_integrable hδ ξ cu hφ hc hs
  have Iv := adjoint_product_integrable hδ ξ cv hφ hc hs
  have IF := test_product_integrable ξ cF hφ.continuous hc
    (fun _ hx => ball_subset_closedBall (hs hx))
  have IG := test_product_integrable ξ cG hφ.continuous hc
    (fun _ hx => ball_subset_closedBall (hs hx))
  simp only [sub_mul]
  rw [integral_sub Iu Iv,integral_sub IF IG,hu φ hφ hc hs,hv φ hφ hc hs]

/-- Identical loads cancel without any regularity assumption on that common
load. Only the two actual left pairings need subtraction integrability. -/
theorem sub_same_source {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u v F : ℂ → ℝ}
    (cu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (cv : ContinuousOn v (closedBall ξ (δ*Real.exp T)))
    (hu : WeakEquation δ ξ T u F) (hv : WeakEquation δ ξ T v F) :
    WeakEquation δ ξ T (fun x => u x-v x) (fun _ => 0) := by
  intro φ hφ hc hs
  have Iu := adjoint_product_integrable hδ ξ cu hφ hc hs
  have Iv := adjoint_product_integrable hδ ξ cv hφ hc hs
  simp only [sub_mul]
  rw [integral_sub Iu Iv,hu φ hφ hc hs,hv φ hφ hc hs,sub_self]
  simp

end PDELibNextR21.WeakEquationAlgebra
