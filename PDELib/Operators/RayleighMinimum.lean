module

public import PDELib.Operators.CompactEnergySpectrum

/-! # Minimum of the Rayleigh quotient
紧嵌入的算子范数决定第一特征值。本模块同时证明极值达到及 Euler 方程。
-/
@[expose] public noncomputable section
open Set Filter InnerProductSpace
open scoped InnerProductSpace
namespace PDELib.Operators.CompactEnergySpectrum
variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

/-- Sharp lower bound, unit energy minimizer and the weak eigenvalue identity. -/
theorem rayleigh_minimum (j : H →L[ℝ] L) (hj : IsCompactOperator j) (hn : j ≠ 0) :
    0 < (‖j‖ ^ 2)⁻¹ ∧ (∀ v, (‖j‖ ^ 2)⁻¹ * ‖j v‖ ^ 2 ≤ ‖v‖ ^ 2) ∧
    ∃ w : H, ‖w‖ = 1 ∧ ‖j w‖ = ‖j‖ ∧ Mode j (‖j‖ ^ 2)⁻¹ w := by
  have hp : 0 < ‖j‖ := norm_pos_iff.mpr hn
  have bound (x : H) : ‖j x‖ ^ 2 ≤ ‖j‖ ^ 2 * ‖x‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (j.le_opNorm x) 2
  obtain ⟨w,hw,hjw⟩ := PDELib.Variational.compact_norm_attained j hj hn
  refine ⟨by positivity, fun x => ?_, w, hw, hjw, ?_⟩
  · rw [inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hp), mul_comm]
    exact bound x
  intro v
  let f (t : ℝ) := ‖j w + t • j v‖^2 - ‖j‖^2 * ‖w + t • v‖^2
  have hm : IsLocalMax f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change f t ≤ f 0
    simp only [f, zero_smul,add_zero,hw,hjw,one_pow,mul_one,sub_self,sub_nonpos]
    simpa only [map_add, map_smul] using bound (w + t • v)
  have hH : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add w
  have hL : HasDerivAt (fun t : ℝ => j w + t • j v) (j v) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (j v)).const_add (j w)
  have hd : HasDerivAt f
      (2 * inner ℝ (j w + (0:ℝ) • j v) (j v) - ‖j‖ ^ 2 * (2 * inner ℝ (w + (0:ℝ) • v) v)) 0 := by
    simpa only [f, Pi.sub_def] using (hL.norm_sq.sub
      (hH.norm_sq.const_mul (‖j‖^2)))
  have dz := hm.hasDerivAt_eq_zero hd
  simp only [zero_smul,add_zero] at dz
  rw [inv_mul_eq_div, eq_div_iff (ne_of_gt (sq_pos_of_pos hp))]
  nlinarith [dz, real_inner_comm (j v) (j w), real_inner_comm v w]
end PDELib.Operators.CompactEnergySpectrum
