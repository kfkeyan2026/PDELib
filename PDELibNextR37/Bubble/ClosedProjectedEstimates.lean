import PDELibNextR37.Bubble.ClosedProjectedData

/-!
# Proved projected coefficient and residual bounds in the original closure norm

Original private PDELib R37 proofs by OpenAI Codex (contributor closure_r37).
The accepted R23 physical coefficient estimates are transferred by density of
the actual open domain to the R36 closure-space cubic norm. The signed residual
is the continuous coefficient difference, not a boundary second derivative.
No residual or multiplication bound is assumed. Retain inherited authors and
licenses. Personal research use only; no external publication or transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR37.ClosedProjectedEstimates
open PDELibNextR7.MovingProjection
open PDELibNextR36.SourceNorm
open PDELibNextR8.WeightedSource
open ClosedProjectedData

/-- The original projected residual has size O(δ) in the actual closure-space
cubic source norm, with the same explicit geometric constant as R23. -/
theorem defect_sourceNorm (D : Domain) {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) :
    sourceNorm D hδ ξ (defectMap D hδ hd hsep)≤residualConstant d R r*δ := by
  apply sourceNorm_le_of_interior D hδ ξ _
    (mul_nonneg (residualConstant_nonneg d R r hd hr) hδ.le)
  intro x
  have H := ((PDELibNextR23.ProjectedCoefficient.defect hδ hδ1 hd hr hsep houter hball).norm_coe_le_norm x).trans
      (PDELibNextR23.ProjectedCoefficient.defect_norm hδ hδ1 hd hr hsep houter hball)
  simpa only [Real.norm_eq_abs,PDELibNextR23.ProjectedCoefficient.defect_apply,abs_mul,
    abs_of_pos (weight_pos hδ ξ x),defectMap_apply] using H

/-- The matched projected potential has a concentration-uniform original
weighted norm; this is not a bound on its unweighted peak height. -/
theorem coefficient_sourceNorm (D : Domain) {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) :
    sourceNorm D hδ ξ (coefficientMap D hδ hd hsep)≤8+residualConstant d R r*δ := by
  apply sourceNorm_le_of_interior D hδ ξ _
    (by have H := residualConstant_nonneg d R r hd hr; positivity)
  intro x
  have H := ((PDELibNextR23.ProjectedCoefficient.coefficient hδ hδ1 hd hr hsep houter hball).norm_coe_le_norm x).trans
      (PDELibNextR23.ProjectedCoefficient.coefficient_norm hδ hδ1 hd hr hsep houter hball)
  simpa only [Real.norm_eq_abs,PDELibNextR23.ProjectedCoefficient.coefficient_apply,abs_mul,
    abs_of_pos (weight_pos hδ ξ x),coefficientMap_apply] using H

/-- Actual multiplication by the physical coefficient defect is O(δ) from
unweighted continuous corrections to the original weighted source space. -/
theorem defect_mul_sourceNorm (D : Domain) {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (u : C(closure D.region,ℝ)) :
    sourceNorm D hδ ξ (defectMap D hδ hd hsep*u)≤residualConstant d R r*δ*‖u‖ := by
  have hE := defect_sourceNorm D hδ hδ1 hd hr hsep houter hball
  have hC : 0≤residualConstant d R r*δ :=
    mul_nonneg (residualConstant_nonneg d R r hd hr) hδ.le
  apply sourceNorm_le D hδ ξ _ (mul_nonneg hC (norm_nonneg u))
  intro x
  have hu : |u x|≤‖u‖ := by simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm x
  have he := (weighted_pointwise D hδ ξ (defectMap D hδ hd hsep) x).trans hE
  simp only [ContinuousMap.mul_apply,abs_mul]
  calc
    _ = (sourceWeight (δ^2) ξ x*|defectMap D hδ hd hsep x|)*|u x| := by ring
    _ ≤ (residualConstant d R r*δ)*‖u‖ := mul_le_mul he hu (abs_nonneg _) hC

end PDELibNextR37.ClosedProjectedEstimates
