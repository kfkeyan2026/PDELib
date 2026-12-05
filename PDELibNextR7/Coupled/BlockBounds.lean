import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic

/-! Original private PDELib R7 proofs. Uses mathlib's continuous-linear-map product
API (Jan-David Salchow, Sébastien Gouëzel, Jean Lo and mathlib contributors).
Four operator bounds are converted to a bound in a component-weighted maximum norm.
No assertion is made here that a particular concentrating PDE has these inverses. -/
noncomputable section
namespace PDELibNextR7.Coupled
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The four blocks act on the product equipped with its maximum norm. -/
def blocks (A B C D : E →L[ℝ] E) : E × E →L[ℝ] E × E :=
  (A.comp (ContinuousLinearMap.fst ℝ E E) + B.comp (ContinuousLinearMap.snd ℝ E E)).prod
  (C.comp (ContinuousLinearMap.fst ℝ E E) + D.comp (ContinuousLinearMap.snd ℝ E E))

@[simp] theorem blocks_apply (A B C D : E →L[ℝ] E) (x : E × E) :
    blocks A B C D x = (A x.1+B x.2,C x.1+D x.2) := rfl

/-- Similarity transform by `(x,y) ↦ (a*x,b*y)`. -/
def weightedBlocks (A B C D : E →L[ℝ] E) (a b : ℝ) : E × E →L[ℝ] E × E :=
  blocks A ((b/a) • B) ((a/b) • C) D

@[simp] theorem weightedBlocks_apply (A B C D : E →L[ℝ] E) (a b : ℝ) (x : E × E) :
    weightedBlocks A B C D a b x =
      (A x.1+(b/a) • B x.2,(a/b) • C x.1+D x.2) := rfl

theorem blocks_bound (A B C D : E →L[ℝ] E) :
    ‖blocks A B C D‖ ≤ max (‖A‖+‖B‖) (‖C‖+‖D‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [blocks_apply,Prod.norm_def]
  apply max_le
  · calc
      ‖A x.1+B x.2‖ ≤ ‖A‖*‖x.1‖+‖B‖*‖x.2‖ :=
        (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) (B.le_opNorm _))
      _ ≤ (‖A‖+‖B‖)*‖x‖ := by
        nlinarith [mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg A),
          mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg B)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)
  · calc
      ‖C x.1+D x.2‖ ≤ ‖C‖*‖x.1‖+‖D‖*‖x.2‖ :=
        (norm_add_le _ _).trans (add_le_add (C.le_opNorm _) (D.le_opNorm _))
      _ ≤ (‖C‖+‖D‖)*‖x‖ := by
        nlinarith [mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg C),
          mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg D)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)

/-- Computable weighted row criterion; no contractivity premise is used. -/
theorem weightedBlocks_bound (A B C D : E →L[ℝ] E) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    ‖weightedBlocks A B C D a b‖ ≤
      max (‖A‖+(b/a)*‖B‖) ((a/b)*‖C‖+‖D‖) := by
  simpa only [weightedBlocks,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos hb ha),abs_of_pos (div_pos ha hb)]
    using blocks_bound A ((b/a) • B) ((a/b) • C) D

/-- Exact conjugacy, ensuring that the weighted matrix really represents the
same original operator after changing the two component scales. -/
theorem weightedBlocks_conjugacy (A B C D : E →L[ℝ] E)
    {a b : ℝ} (ha : a≠0) (hb : b≠0) (x : E × E) :
    (a • (weightedBlocks A B C D a b x).1,
     b • (weightedBlocks A B C D a b x).2) = blocks A B C D (a • x.1,b • x.2) := by
  simp only [weightedBlocks_apply,blocks_apply,smul_add,map_smul,smul_smul]
  congr 1 <;> congr 1 <;> field_simp

end PDELibNextR7.Coupled
