import PDELibNextR40R.Bubble.PhysicalResponsePDE
import PDELibNextR39.Bubble.DetunedDerivativeTools

/-!
# Continuity of the genuine weighted source and corrected potential

Original private PDELib R42 proofs by OpenAI Codex (contributor source_regular_r42).
The original cubic source norm is controlled by multiplication by its actual
continuous weight on the compact domain closure. The exponential is the genuine
Banach-space map already strictly differentiated in R39. This module proves
continuity of the actual corrected source and potential at a fixed scale and
centre. It does not assert inverse continuity, joint scale/centre regularity,
Robin closure or a reduced zero. All inherited PDELib, Mathlib and
DifferentialGeometry authors and licenses retained. Personal research only.
-/
noncomputable section
open Set Metric
namespace PDELibNextR42.SourceContinuity
open PDELibNextR7.MovingProjection
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR36.SourceNorm
open PDELibNextR37.ActualComplementCorrection (field)
open PDELibNextR40R.PhysicalResponsePDE (expTotal)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- A concrete fixed-scale comparison constant for the original source norm. -/
def weightBound (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) : ℝ :=
  ‖weighted D hδ ξ 1‖

theorem weightBound_nonneg (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) :
    0 ≤ weightBound D hδ ξ := norm_nonneg _

theorem weighted_eq_mul (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (f : C(closure D.region, ℝ)) :
    weighted D hδ ξ f = weighted D hδ ξ 1 * f := by
  ext x
  simp only [weighted, ContinuousMap.coe_mk, ContinuousMap.one_apply,
    ContinuousMap.mul_apply, mul_one]

/-- This bound is for a fixed scale and centre; no scale-uniform unweighted
source estimate is asserted. -/
theorem sourceNorm_le_weightBound (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (f : C(closure D.region, ℝ)) :
    sourceNorm D hδ ξ f ≤ weightBound D hδ ξ * ‖f‖ := by
  unfold sourceNorm weightBound
  rw [weighted_eq_mul]
  exact norm_mul_le _ _

theorem continuous_sourceNorm (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) :
    Continuous (sourceNorm D hδ ξ) := by
  have he : sourceNorm D hδ ξ =
      fun f : C(closure D.region, ℝ) => ‖weighted D hδ ξ 1 * f‖ := by
    funext f
    rw [sourceNorm, weighted_eq_mul]
  rw [he]
  exact (continuous_const.mul continuous_id).norm

/-- Continuity of the actual exponential of projected bubble plus correction. -/
theorem continuous_expTotal (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0 < δ) (hd : 0 < d) (hsep : Separated D d ξ) :
    Continuous (expTotal D hδ hd hsep) := by
  have he : Continuous (PDELibNextR38.DetunedStability.expMap D) :=
    continuous_iff_continuousAt.mpr (fun u =>
      (PDELibNextR39.DetunedSourceCalculus.expMap_hasStrictFDerivAt D u).continuousAt)
  exact he.comp (continuous_const.add continuous_id)

theorem continuousAt_expTotal_field (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0 < δ) (hd : 0 < d) (hsep : Separated D d ξ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region)
    {W : ℝ → Complement D hδ ξ hball} {ℓ : ℝ} (hW : ContinuousAt W ℓ) :
    ContinuousAt (fun t => expTotal D hδ hd hsep (field D hδ ξ hball (W t))) ℓ := by
  exact (continuous_expTotal D hδ hd hsep).continuousAt.comp
    ((PDELibNextR39.DetunedDerivativeTools.fieldCLM D hδ ξ hball).continuous.continuousAt.comp hW)

theorem continuousOn_expTotal_field (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0 < δ) (hd : 0 < d) (hsep : Separated D d ξ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region)
    {W : ℝ → Complement D hδ ξ hball} {s : Set ℝ} (hW : ContinuousOn W s) :
    ContinuousOn (fun t => expTotal D hδ hd hsep (field D hδ ξ hball (W t))) s := by
  exact (continuous_expTotal D hδ hd hsep).comp_continuousOn
    ((PDELibNextR39.DetunedDerivativeTools.fieldCLM D hδ ξ hball).continuous.comp_continuousOn hW)

theorem continuousAt_physicalPotential (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0 < δ) (hd : 0 < d) (hsep : Separated D d ξ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region)
    {W : ℝ → Complement D hδ ξ hball} {ℓ : ℝ} (hW : ContinuousAt W ℓ) :
    ContinuousAt (fun t => t • expTotal D hδ hd hsep (field D hδ ξ hball (W t))) ℓ := by
  exact continuousAt_id.smul (continuousAt_expTotal_field D hδ hd hsep hball hW)

theorem continuousOn_physicalPotential (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0 < δ) (hd : 0 < d) (hsep : Separated D d ξ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region)
    {W : ℝ → Complement D hδ ξ hball} {s : Set ℝ} (hW : ContinuousOn W s) :
    ContinuousOn (fun t => t • expTotal D hδ hd hsep (field D hδ ξ hball (W t))) s := by
  exact continuousOn_id.smul (continuousOn_expTotal_field D hδ hd hsep hball hW)

end PDELibNextR42.SourceContinuity
