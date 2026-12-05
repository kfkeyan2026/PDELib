import PDELibNextR39.Bubble.DetunedSourceCalculus

/-!
# Proved weighted bounds for the actual load and state derivatives

Original private PDELib R39 proofs by OpenAI Codex (contributor calculus_r39).
The actual linearized coefficient is estimated in the unchanged cubic source
norm using the accepted residual and exponential mean-value estimates. No
inverse or derivative smallness is assumed; final geometric applications supply
actual coefficient bounds. Inherited authors and licenses retained. Private only.
-/
noncomputable section
open Set Metric
namespace PDELibNextR39.DetunedDerivativeBounds
open PDELibNextR7.MovingProjection
open PDELibNextR36.SourceNorm
open PDELibNextR38.DetunedStability (expMap expMap_norm)
open DetunedSourceCalculus

/-- Supremum-norm estimate for the actual exponential slope. -/
theorem expMap_sub_one_bound (D : Domain) {θ : ℝ} (hθ : 0≤θ) (hθ1 : θ≤1)
    (u : C(closure D.region,ℝ)) (hu : ‖u‖≤θ) :
    ‖expMap D u-1‖≤Real.exp 1*θ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.exp_pos 1).le hθ)).mpr
  intro x
  have hx : |u x|≤θ := (show |u x|≤‖u‖ by simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm x).trans hu
  have H := PDELibNextR7.Nonlinear.Exponential.slope_bound (hx.trans hθ1)
  apply (show ‖(expMap D u-1) x‖≤Real.exp 1*|u x| by
    simpa only [ContinuousMap.sub_apply,ContinuousMap.one_apply,expMap,ContinuousMap.coe_mk,
      Real.norm_eq_abs,PDELibNextR7.Nonlinear.Exponential.slope] using H).trans
  exact mul_le_mul_of_nonneg_left hx (Real.exp_pos 1).le

/-- The derivative coefficient separates into the actual defect and a small
exponential slope, avoiding the concentrating unweighted coefficient norm. -/
theorem stateField_decompose (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) :
    stateField D hδ hd hsep σ u= -PDELibNextR38.DetunedData.defectMap D hδ hd hsep σ+
      PDELibNextR38.DetunedData.coefficientMap D hδ hd hsep σ*(expMap D u-1) := by
  unfold stateField parameterField PDELibNextR38.DetunedData.defectMap
  ring

theorem stateField_sourceNorm_bound (D : Domain) {δ d a b θ : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ))
    (hE : sourceNorm D hδ ξ (PDELibNextR38.DetunedData.defectMap D hδ hd hsep σ)≤a)
    (hA : sourceNorm D hδ ξ (PDELibNextR38.DetunedData.coefficientMap D hδ hd hsep σ)≤b)
    (hθ : 0≤θ) (hθ1 : θ≤1) (hu : ‖u‖≤θ) :
    sourceNorm D hδ ξ (stateField D hδ hd hsep σ u)≤a+b*Real.exp 1*θ := by
  have hb : 0≤b := (sourceNorm_nonneg D hδ ξ _).trans hA
  rw [stateField_decompose]
  apply (sourceNorm_add_le D hδ ξ _ _).trans
  rw [sourceNorm_neg]
  have hp := PDELibNextR37.ClosedExponential.sourceNorm_mul_le D hδ ξ
    (PDELibNextR38.DetunedData.coefficientMap D hδ hd hsep σ) (expMap D u-1)
  have hmul := hp.trans (mul_le_mul hA (expMap_sub_one_bound D hθ hθ1 u hu)
    (norm_nonneg _) hb)
  nlinarith

/-- The actual state derivative acting on an arbitrary physical direction. -/
theorem stateDerivative_sourceNorm_bound (D : Domain) {δ d a b θ : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ))
    (hE : sourceNorm D hδ ξ (PDELibNextR38.DetunedData.defectMap D hδ hd hsep σ)≤a)
    (hA : sourceNorm D hδ ξ (PDELibNextR38.DetunedData.coefficientMap D hδ hd hsep σ)≤b)
    (hθ : 0≤θ) (hθ1 : θ≤1) (hu : ‖u‖≤θ) (v : C(closure D.region,ℝ)) :
    sourceNorm D hδ ξ (stateDerivative D hδ hd hsep σ u v)≤
      (a+b*Real.exp 1*θ)*‖v‖ := by
  rw [stateDerivative_apply]
  exact (PDELibNextR37.ClosedExponential.sourceNorm_mul_le D hδ ξ _ v).trans
    (mul_le_mul_of_nonneg_right
      (stateField_sourceNorm_bound D hδ hd hsep σ u hE hA hθ hθ1 hu) (norm_nonneg _))

theorem parameterField_sourceNorm_bound (D : Domain) {δ d b : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ))
    (hA : sourceNorm D hδ ξ (PDELibNextR38.DetunedData.coefficientMap D hδ hd hsep σ)≤b)
    (hu : ‖u‖≤1) : sourceNorm D hδ ξ (parameterField D hδ hd hsep σ u)≤b*Real.exp 1 := by
  have hb : 0≤b := (sourceNorm_nonneg D hδ ξ _).trans hA
  exact (PDELibNextR37.ClosedExponential.sourceNorm_mul_le D hδ ξ _ _).trans
    (mul_le_mul hA (expMap_norm D u hu) (norm_nonneg _) hb)

end PDELibNextR39.DetunedDerivativeBounds
