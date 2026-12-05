module

public import PDELib.Operators.Neumann
public import PDELib.Perturbation.ResidualCertificate
public import Mathlib.Tactic.Ring

/-! Finite regular expansions, verified by substitution in the original equation. -/
@[expose] public section
noncomputable section

namespace PDELib.Perturbation.Expansion
open PDELib.Operators.Neumann
open Metric
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First n terms of the expansion for (I − εA)u = f. -/
def partialSum (A : E →L[ℝ] E) (ε : ℝ) (f : E) (n : ℕ) : E :=
  ∑ j ∈ Finset.range n, ε ^ j • ((A ^ j) f)

theorem partialSum_residual (A : E →L[ℝ] E) (ε : ℝ) (f : E) (n : ℕ) :
    partialSum A ε f n - ε • A (partialSum A ε f n) =
      f - ε ^ n • ((A ^ n) f) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum, Finset.sum_range_succ]
    change (partialSum A ε f n + _) - ε • A (partialSum A ε f n + _) = _
    rw [map_add, smul_add, map_smul, smul_smul, pow_succ' ε, pow_succ' A]
    change _ = f - (ε * ε ^ n) • A ((A ^ n) f)
    abel_nf at *
    grind

/-- A geometric error bound valid at every order, including the empty truncation. -/
theorem error_le [CompleteSpace E] (A : E →L[ℝ] E) (ε : ℝ) (f : E) (n : ℕ)
    (hq : ‖ε • A‖ < 1) :
    ‖oneSubInverse (ε • A) hq f - partialSum A ε f n‖ ≤
      |ε| ^ n * ‖A‖ ^ n * ‖f‖ / (1 - ‖ε • A‖) := by
  let e := oneSubInverse (ε • A) hq f - partialSum A ε f n
  have h : e - (ε • A) e = ε ^ n • ((A ^ n) f) := by
    dsimp [e]
    rw [map_sub]
    have h₁ := oneSubInverse_equation (ε • A) hq f
    have h₂ := partialSum_residual A ε f n
    change partialSum A ε f n - (ε • A) (partialSum A ε f n) = _ at h₂
    abel_nf at *
    grind
  have he := oneSubInverse_unique (ε • A) hq _ e h
  change ‖e‖ ≤ _
  rw [he]
  refine (oneSubInverse_bound _ hq _).trans (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hq).le)
  rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  clear he h e
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' A, pow_succ' ‖A‖, mul_assoc]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg A))

/-- Validation of an arbitrary nonlinear polynomial ansatz by its fixed-point
residual. The order n and the list of coefficients are chosen by the client. -/
theorem validate_polynomial (T : E → E) (u a : E) (c : ℕ → E)
    (ε r C : ℝ) (n : ℕ) {K : ℝ≥0} (hK : K < 1)
    (hl : LipschitzOnWith K T (closedBall a r))
    (hu : u ∈ closedBall a r) (hfix : T u = u)
    (hp : (∑ j ∈ Finset.range (n+1), ε ^ j • c j) ∈ closedBall a r)
    (hres : dist (∑ j ∈ Finset.range (n+1), ε ^ j • c j)
      (T (∑ j ∈ Finset.range (n+1), ε ^ j • c j)) ≤ C * |ε| ^ (n+1)) :
    dist (∑ j ∈ Finset.range (n+1), ε ^ j • c j) u ≤ C * |ε| ^ (n+1) / (1 - (K : ℝ)) := by
  let p := ∑ j ∈ Finset.range (n+1), ε ^ j • c j
  have hdist := dist_triangle p (T p) u
  have hh := hl.dist_le_mul p hp u hu
  rw [hfix] at hh
  apply (le_div_iff₀ (sub_pos.mpr (show (K : ℝ) < 1 from hK))).mpr
  change dist p (T p) ≤ _ at hres
  change dist p u * _ ≤ _
  linarith [hdist, hh, hres, mul_comm (dist p u) (K : ℝ)]

end PDELib.Perturbation.Expansion
