import PDELibNextR23.Bubble.ProjectedCoefficient

/-!
# Improved nonlinear bounds for the actual projected potential

Original private PDELib R23 proofs by OpenAI Codex /geometry_plan_r23.
These refine the accepted R8 WeightedCorrectionData estimates using the
proved operator coefficient bound 8 + Cδ, with the signed convention for
Δ + V. The underlying exponential Taylor estimates are the attributed R7
analysis. Every source is the original physical projected coefficient times
the true exponential remainder. No inverse or solution is assumed.
Retain all inherited authorship and personal research-use scope.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR23.ProjectedCoefficient
open PDELibNextR7.MovingProjection
open PDELibNextR7.Nonlinear.Exponential
open PDELibNextR8.WeightedSource

/-- The signed exponential correction source for Δ + V_projected. -/
def nonlinear {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (u : Space D) (hu : ‖u‖≤1) : Space D :=
  nonlinearMap (-coefficient hδ hδ1 hd hr hsep houter hball) u hu

@[simp] theorem nonlinear_apply {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (u : Space D) (hu : ‖u‖≤1) (x : D.region) :
    nonlinear hδ hδ1 hd hr hsep houter hball u hu x=
      -(sourceWeight (δ^2) ξ x*potential D δ ξ x*remainder (u x)) := by
  simp [nonlinear,coefficient_apply]

theorem nonlinear_decode {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (u : Space D) (hu : ‖u‖≤1) (x : D.region) :
    decode D (δ^2) ξ (nonlinear hδ hδ1 hd hr hsep houter hball u hu) x=
      -potential D δ ξ x*(Real.exp (u x)-1-u x) := by
  unfold decode
  rw [nonlinear_apply]
  unfold remainder
  field_simp [(weight_positive (sq_pos_of_pos hδ) ξ x).ne']

theorem nonlinear_zero {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hzero : ‖(0:Space D)‖≤1) :
    nonlinear hδ hδ1 hd hr hsep houter hball 0 hzero=0 := by
  ext x
  simp [nonlinear_apply]

/-- Sharp small-scale coefficient control replaces the older 8 exp(cap) bound. -/
theorem nonlinear_quadratic {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (u : Space D) (hu : ‖u‖≤1) :
    ‖nonlinear hδ hδ1 hd hr hsep houter hball u hu‖≤
      (8+residualConstant d R r*δ)*Real.exp 1*‖u‖^2 := by
  have H := nonlinearMap_quadratic (-coefficient hδ hδ1 hd hr hsep houter hball) u hu
  rw [norm_neg] at H
  exact H.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (coefficient_norm hδ hδ1 hd hr hsep houter hball)
      (Real.exp_pos 1).le) (sq_nonneg _))

theorem nonlinear_difference {D : Domain} {δ d R r θ : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hθ : 0≤θ) (hθ1 : θ≤1)
    (u v : Space D) (hu : ‖u‖≤θ) (hv : ‖v‖≤θ) :
    ‖nonlinear hδ hδ1 hd hr hsep houter hball u (hu.trans hθ1)-
      nonlinear hδ hδ1 hd hr hsep houter hball v (hv.trans hθ1)‖≤
      ((8+residualConstant d R r*δ)*Real.exp 1*θ)*‖u-v‖ := by
  have H := nonlinearMap_difference hθ hθ1
    (-coefficient hδ hδ1 hd hr hsep houter hball) u v hu hv
  rw [norm_neg] at H
  exact H.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (coefficient_norm hδ hδ1 hd hr hsep houter hball)
        (Real.exp_pos 1).le) hθ) (norm_nonneg _))

end PDELibNextR23.ProjectedCoefficient
