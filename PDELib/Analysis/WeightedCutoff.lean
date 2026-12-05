module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-! Weighted finite Fourier sums. Modes may be any integers; the truncation set
need not be symmetric. The estimates apply directly to finite approximations. -/
@[expose] public section
noncomputable section
namespace PDELib.Analysis.WeightedCutoff
open Finset
variable {ι : Type*} [DecidableEq ι]
def cutoff (S : Finset ι) (u : ι → ℂ) (i : ι) : ℂ := if i ∈ S then u i else 0

theorem nested {S T : Finset ι} (h : S ⊆ T) (u : ι → ℂ) :
    cutoff S (cutoff T u) = cutoff S u := by
  funext i
  by_cases hi : i ∈ S
  · simp [cutoff, hi, h hi]
  · simp [cutoff, hi]

def modeSum (S : Finset ι) (w : ι → ℝ) (u : ι → ℂ) : ℝ := ∑ i ∈ S, w i * ‖u i‖

theorem tail_bound (S T : Finset ι) (w W : ι → ℝ) (u : ι → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hW : ∀ i ∈ S, 0 ≤ W i) (hw : ∀ i ∈ S, i ∉ T → w i ≤ C * W i) :
    modeSum S w (fun i => u i - cutoff T u i) ≤ C * modeSum S W u := by
  unfold modeSum
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  change w i * ‖u i - cutoff T u i‖ ≤ _
  by_cases ht : i ∈ T
  · simpa [cutoff, ht] using
      mul_nonneg hC (mul_nonneg (hW i hi) (norm_nonneg (u i)))
  · simp only [cutoff, ht, ite_false, sub_zero, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw i hi ht) (norm_nonneg _)

/-- A cutoff multiplier fails to commute with convolution by exactly its
variation across interacting modes. -/
def convolution (S : Finset ℤ) (b u : ℤ → ℂ) (k : ℤ) : ℂ := ∑ j ∈ S, b j * u (k-j)

theorem commutator (S : Finset ℤ) (m b u : ℤ → ℂ) (k : ℤ) :
    m k * convolution S b u k - convolution S b (fun j => m j * u j) k =
      ∑ j ∈ S, (m k - m (k-j)) * b j * u (k-j) := by
  simp only [convolution, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

/-- The first moment of the interaction kernel controls the commutator when the
symbol difference is bounded by L times the mode separation. -/
theorem commutator_bound (S : Finset ℤ) (m b u : ℤ → ℂ) (k : ℤ) {L : ℝ}
    (hm : ∀ j ∈ S, ‖m k - m (k-j)‖ ≤ L * |(j : ℝ)|) :
    ‖m k * convolution S b u k - convolution S b (fun j => m j * u j) k‖ ≤
      L * ∑ j ∈ S, |(j : ℝ)| * ‖b j‖ * ‖u (k-j)‖ := by
  rw [commutator, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j hj
  simp only [norm_mul]
  calc _ ≤ (L * |(j : ℝ)|) * ‖b j‖ * ‖u (k-j)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hm j hj) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring
end PDELib.Analysis.WeightedCutoff
