module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic

/-! Global inversion of a Lipschitz strongly monotone nonlinear Hilbert-space operator. -/
public section
open scoped NNReal
namespace PDELib.Variational.StrongMonotonicity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A forward step is a contraction for any positive step satisfying τ L² < 2m. -/
theorem exists_unique (A : H → H) {m : ℝ} (hm : 0 < m) {L : ℝ≥0}
    (hmono : ∀ x y, m * ‖x-y‖ ^ 2 ≤ inner ℝ (x-y) (A x-A y))
    (hlip : LipschitzWith L A) (f : H) : ∃! u, A u = f := by
  let τ := m / (1 + (L:ℝ)^2)
  have hτ : 0 < τ := div_pos hm (by positivity)
  have hstep : τ * (L:ℝ)^2 < 2*m := by
    have hh : τ * (1+(L:ℝ)^2) = m := div_mul_cancel₀ _ (by positivity)
    nlinarith
  let q := max 0 (1 - 2*τ*m + (τ*(L:ℝ))^2)
  have hq : 0 ≤ q := le_max_left _ _
  have hq' : q < 1 := by
    apply max_lt (by norm_num)
    nlinarith [mul_pos hτ (sub_pos.mpr hstep)]
  let K : ℝ≥0 := ⟨Real.sqrt q, Real.sqrt_nonneg _⟩
  have hK : K < 1 := by
    change Real.sqrt q < (1:ℝ)
    exact (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hq')
  let T (x : H) := x - τ • (A x - f)
  have hT : ContractingWith K T := by
    refine ⟨hK,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    have diff : T x - T y = (x-y) - τ • (A x-A y) := by
      simp only [T, smul_sub]
      abel
    rw [dist_eq_norm, dist_eq_norm, diff]
    have he := norm_sub_sq_real (x-y) (τ • (A x - A y))
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hτ] at he
    have hb : ‖A x - A y‖ ≤ (L:ℝ)*‖x-y‖ := by simpa [dist_eq_norm] using hlip.dist_le_mul x y
    have hs := sq_le_sq' (by linarith [norm_nonneg (A x-A y), L.coe_nonneg, norm_nonneg (x-y)]) hb
    have h1 := mul_le_mul_of_nonneg_left (hmono x y) hτ.le
    have h2 := mul_le_mul_of_nonneg_left hs (sq_nonneg τ)
    have h3 := mul_le_mul_of_nonneg_right (le_max_right 0 (1-2*τ*m+(τ*(L:ℝ))^2)) (sq_nonneg ‖x-y‖)
    change ‖x-y-τ • (A x-A y)‖ ≤ Real.sqrt q * ‖x-y‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg q) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hq]
    change _ ≤ q * ‖x-y‖^2
    change _ ≤ q * ‖x-y‖^2 at h3
    nlinarith
  have iff' (x : H) : T x = x ↔ A x = f := by
    simp [T, sub_eq_self, smul_eq_zero, ne_of_gt hτ, sub_eq_zero]
  exact ⟨hT.fixedPoint T,(iff' _).mp hT.fixedPoint_isFixedPt,
    fun v hv => hT.fixedPoint_unique ((iff' v).mpr hv)⟩
end PDELib.Variational.StrongMonotonicity
