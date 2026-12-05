import PDELibNextR24.Bubble.ProjectedNonlinearCorrection

/-!
# Explicit admissible scales for the actual geometric Gelfand residual

Original private PDELib R24 proofs by OpenAI Codex /nonlinear_r24.
The radius has a positive scale-independent lower bound. A concrete positive
threshold implies both the genuine Neumann geometric condition and smallness
of the actual encoded projection residual. No residual estimate, inverse, or
solution is introduced as an assumption; the geometric bound is the credited
R8/R23 theorem. These estimates do not remove the contained-disk interface or
prove that augmentation multipliers vanish. Preserve inherited authorship
and personal research-use restrictions.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR24.ProjectedResidualSmallness
open PDELibNextR7.MovingProjection
open PDELibNextR8.WeightedSource
open PDELibNextR16.FullLinear (inverseConstant inverseConstant_nonneg)
open PDELibNextR23
open ProjectedNonlinearCorrection

/-- A single positive radius works below the unit scale. -/
theorem radius_uniform_lower {δ d R r : ℝ} (hδ : 0<δ) (hδ1 : δ^2≤1)
    (hd : 0<d) (hr : 0<r) : radius 1 d R r≤radius δ d R r := by
  have hδle : δ≤1 := by nlinarith
  have hC := inverseConstant_nonneg
  have hK := coefficientBound_nonneg (R:=R) hδ hd hr
  have hres := residualConstant_nonneg d R r hd hr
  unfold radius
  apply one_div_le_one_div_of_le (by positivity)
  have H := mul_le_mul_of_nonneg_left hδle hres
  have H' := mul_le_mul_of_nonneg_left H
    (show 0≤4*inverseConstant*Real.exp 1 by positivity)
  nlinarith

/-- The actual projection residual satisfies the nonlinear source condition
under a quantitative geometric inequality independent of the varying radius. -/
theorem residual_admissible {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region)
    (hres : 2*inverseConstant*residualConstant d R r*δ≤radius 1 d R r/2) :
    2*inverseConstant*‖ProjectedCoefficient.defect hδ hδ1 hd hr hsep houter hball‖≤
      radius δ d R r/2 := by
  have H := mul_le_mul_of_nonneg_left
    (ProjectedCoefficient.defect_norm hδ hδ1 hd hr hsep houter hball)
    (show 0≤2*inverseConstant from mul_nonneg (by norm_num) inverseConstant_nonneg)
  have H' : 2*inverseConstant*‖ProjectedCoefficient.defect hδ hδ1 hd hr hsep houter hball‖≤
      2*inverseConstant*residualConstant d R r*δ := by simpa only [mul_assoc] using H
  exact (H'.trans hres).trans (by nlinarith [radius_uniform_lower (R:=R) hδ hδ1 hd hr])

/-- A concrete positive upper threshold, with no division by a possibly zero inverse constant. -/
def admissibleScale (d R r : ℝ) : ℝ :=
  min 1 (radius 1 d R r/(1+4*inverseConstant*residualConstant d R r))

theorem admissibleScale_pos {d R r : ℝ} (hd : 0<d) (hr : 0<r) :
    0<admissibleScale d R r := by
  have hC := inverseConstant_nonneg
  have hres := residualConstant_nonneg d R r hd hr
  have hρ := radius_pos (R:=R) (by norm_num : (0:ℝ)<1) hd hr
  unfold admissibleScale
  positivity

theorem admissibleScale_le_one (d R r : ℝ) : admissibleScale d R r≤1 := min_le_left _ _

/-- Every positive scale below the explicit threshold has all three genuine
geometric/nonlinear smallness properties; no unknown field is a premise. -/
theorem scale_conditions {δ d R r : ℝ} (hδ : 0<δ) (hd : 0<d) (hr : 0<r)
    (hδscale : δ≤admissibleScale d R r) :
    δ^2≤1 ∧ inverseConstant*residualConstant d R r*δ≤1/2 ∧
      2*inverseConstant*residualConstant d R r*δ≤radius δ d R r/2 := by
  have hC := inverseConstant_nonneg
  have hres := residualConstant_nonneg d R r hd hr
  have hδle : δ≤1 := hδscale.trans (admissibleScale_le_one d R r)
  have hδsq : δ^2≤1 := by nlinarith
  have hden : 0<1+4*inverseConstant*residualConstant d R r := by positivity
  have H : δ*(1+4*inverseConstant*residualConstant d R r)≤radius 1 d R r :=
    (le_div_iff₀ hden).mp (hδscale.trans (min_le_right _ _))
  have hu : radius 1 d R r≤1 := radius_le_one (R:=R) (by norm_num) hd hr
  have hl := radius_uniform_lower (R:=R) hδ hδsq hd hr
  refine ⟨hδsq,?_,?_⟩ <;> nlinarith

/-- The original encoded residual itself meets the source smallness condition
at every such scale, without postulating that source estimate. -/
theorem admissible_scale_source {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hδscale : δ≤admissibleScale d R r) :
    2*inverseConstant*‖ProjectedCoefficient.defect hδ hδ1 hd hr hsep houter hball‖≤
      radius δ d R r/2 := by
  have H := mul_le_mul_of_nonneg_left
    (ProjectedCoefficient.defect_norm hδ hδ1 hd hr hsep houter hball)
    (show 0≤2*inverseConstant from mul_nonneg (by norm_num) inverseConstant_nonneg)
  have H' : 2*inverseConstant*‖ProjectedCoefficient.defect hδ hδ1 hd hr hsep houter hball‖≤
      2*inverseConstant*residualConstant d R r*δ := by simpa only [mul_assoc] using H
  exact H'.trans (scale_conditions hδ hd hr hδscale).2.2

end PDELibNextR24.ProjectedResidualSmallness
