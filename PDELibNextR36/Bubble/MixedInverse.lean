import PDELibNextR36.Bubble.MixedGram
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform inverse for the concrete multiplier pairing matrix

Original private PDELib R36 proofs by OpenAI Codex (contributor mixed_matrix_r36).
The finite matrix inverse and its constant come from the actual positive
source/test Gram proved in MixedGram. Nothing here assumes nondegeneracy or a
uniform matrix estimate. This is a finite multiplier estimate, not by itself
a PDE right inverse. Retain all inherited author and license notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open scoped Matrix
namespace PDELibNextR36.MixedInverse
open MixedGram

def operator {δ : ℝ} (hδ : 0<δ) (T : ℝ) (ξ : ℂ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.toLin' (matrix hδ T ξ)).toContinuousLinearMap

def inverse {δ : ℝ} (hδ : 0<δ) (T : ℝ) (ξ : ℂ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.toLin' (matrix hδ T ξ)⁻¹).toContinuousLinearMap

theorem operator_apply {δ : ℝ} (hδ : 0<δ) (T : ℝ) (ξ : ℂ)
    (a : Fin 3 → ℝ) (i : Fin 3) :
    operator hδ T ξ a i=∑ j : Fin 3,matrix hδ T ξ i j*a j := rfl

theorem inverse_operator {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (a : Fin 3 → ℝ) : inverse hδ T ξ (operator hδ T ξ a)=a := by
  change (matrix hδ T ξ)⁻¹ *ᵥ (matrix hδ T ξ *ᵥ a)=a
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (ne_of_gt (matrix_det_pos hδ hT ξ))),Matrix.one_mulVec]

theorem operator_inverse {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (a : Fin 3 → ℝ) : operator hδ T ξ (inverse hδ T ξ a)=a := by
  change matrix hδ T ξ *ᵥ ((matrix hδ T ξ)⁻¹ *ᵥ a)=a
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (ne_of_gt (matrix_det_pos hδ hT ξ))),Matrix.one_mulVec]

theorem inverse_eq_unit {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) :
    inverse hδ T ξ=inverse (by norm_num : (0:ℝ)<1) 1 0 := by
  unfold inverse
  rw [matrix_eq_unit hδ hT]

def boundConstant : ℝ := ‖inverse (by norm_num : (0:ℝ)<1) 1 0‖+1

theorem boundConstant_pos : 0<boundConstant := by
  unfold boundConstant
  positivity

/-- A fixed finite constant controls all scales, centres and positive widths. -/
theorem norm_le {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (a : Fin 3 → ℝ) : ‖a‖≤boundConstant*‖operator hδ T ξ a‖ := by
  calc
    ‖a‖ = ‖inverse hδ T ξ (operator hδ T ξ a)‖ := by rw [inverse_operator hδ hT]
    _ ≤ ‖inverse hδ T ξ‖*‖operator hδ T ξ a‖ := (inverse hδ T ξ).le_opNorm _
    _ ≤ _ := by
      rw [inverse_eq_unit hδ hT]
      exact mul_le_mul_of_nonneg_right (by unfold boundConstant; linarith) (norm_nonneg _)

/-- The actual coefficient vector is uniquely recovered from all three pairings. -/
theorem existsUnique_solution {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (b : Fin 3 → ℝ) : ∃! a : Fin 3 → ℝ, operator hδ T ξ a=b := by
  refine ⟨inverse hδ T ξ b,operator_inverse hδ hT ξ b,?_⟩
  intro a ha
  rw [←ha,inverse_operator hδ hT]

end PDELibNextR36.MixedInverse
