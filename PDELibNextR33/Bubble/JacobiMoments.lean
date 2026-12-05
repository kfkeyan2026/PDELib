import PDELibNextR28.Bubble.BubbleMomentDomain

/-!
# Recovery of the actual entire Jacobi coefficients by physical area moments

Original private PDELib R33 proofs by OpenAI Codex /root, 2026.
The functions are the uncut rational scale and translation modes, and the
weights are the original compact physical moment weights. Their evaluated
Gram matrix is reused from R28 with all inherited author and source notices.
Every area integral below is proved integrable. No kernel classification or
complement coercivity is assumed here. Personal research use only.
-/
noncomputable section
open Set MeasureTheory
namespace PDELibNextR33.JacobiMoments
open PDELibNextR28.BubbleMomentModes

def combination (δ : ℝ) (ξ : ℂ) (a : Fin 3 → ℝ) (x : ℂ) : ℝ :=
  ∑ i : Fin 3, a i * jacobi δ ξ i x

theorem combination_continuous {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) (a : Fin 3 → ℝ) :
    Continuous (combination δ ξ a) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (jacobi_continuous hδ ξ i))

theorem combination_abs_le {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) (a : Fin 3 → ℝ) (x : ℂ) :
    |combination δ ξ a x| ≤ ∑ i : Fin 3, |a i| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (PDELibNextR28.BubbleMomentDomain.jacobi_abs_le hδ ξ i x)

theorem pairing_integrable {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) (a : Fin 3 → ℝ) (i : Fin 3) :
    Integrable (fun x => weight δ ξ i x * combination δ ξ a x) :=
  ((weight_continuous hδ ξ i).mul (combination_continuous hδ ξ a)).integrable_of_hasCompactSupport
    (weight_compact hδ ξ i).mul_right

/-- The original area moments recover each coefficient with the actual positive Gram constant. -/
theorem moment_combination {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) (a : Fin 3 → ℝ) (i : Fin 3) :
    (∫ x, weight δ ξ i x * combination δ ξ a x) = gram i * a i := by
  have he : (fun x => weight δ ξ i x * combination δ ξ a x) =
      fun x => ∑ j : Fin 3, a j * (weight δ ξ i x * jacobi δ ξ j x) := by
    funext x
    simp only [combination, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he, integral_finsetSum]
  · simp only [integral_const_mul, actual_gram hδ]
    simp [mul_comm]
  · intro j _
    exact (product_integrable hδ ξ i j).const_mul (a j)

theorem combination_injective {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) :
    Function.Injective (combination δ ξ) := by
  intro a b hab
  funext i
  have h := moment_combination hδ ξ a i
  rw [hab, moment_combination hδ ξ b i] at h
  exact mul_left_cancel₀ (gram_pos i).ne' h.symm

def amplitude (δ : ℝ) (ξ : ℂ) (u : ℂ → ℝ) (i : Fin 3) : ℝ :=
  (∫ x, weight δ ξ i x * u x) / gram i

theorem amplitude_combination {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) (a : Fin 3 → ℝ) :
    amplitude δ ξ (combination δ ξ a) = a := by
  funext i
  simp only [amplitude, moment_combination hδ ξ a i]
  exact mul_div_cancel_left₀ (a i) (gram_pos i).ne'

theorem zero_moments_iff {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) (a : Fin 3 → ℝ) :
    (∀ i : Fin 3, (∫ x, weight δ ξ i x * combination δ ξ a x) = 0) ↔ a = 0 := by
  constructor
  · intro hm
    funext i
    have h := hm i
    rw [moment_combination hδ ξ a i] at h
    exact (mul_eq_zero.mp h).resolve_left (gram_pos i).ne'
  · rintro rfl
    simp [combination]

end PDELibNextR33.JacobiMoments
