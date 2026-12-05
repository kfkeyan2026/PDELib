module

/-
Extracted for PDELib from MultiPeak/LEMultipeaks/Forward/PositiveResolventShift.lean.
The original statement and proof are retained, with namespace adaptation.
See inventory/sources.tsv for sources, credits and licensing.
-/
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
open InnerProductSpace
open scoped RealInnerProductSpace

namespace PDELib.Operators.PositiveResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def resolventShift (G : H →L[ℝ] H) (b : ℝ) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H + (b - 1) • G

omit [CompleteSpace H] in
theorem resolventShift_inner_lower (G : H →L[ℝ] H)
    (hG : ∀ x, 0 ≤ inner ℝ (G x) x) (hGn : ‖G‖ ≤ 1)
    (b : ℝ) (x : H) :
    min 1 b * ‖x‖ ^ 2 ≤ inner ℝ (resolventShift G b x) x := by
  have hupper : inner ℝ (G x) x ≤ ‖x‖ ^ 2 := by
    calc
      inner ℝ (G x) x ≤ ‖G x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ (‖G‖ * ‖x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (G.le_opNorm x) (norm_nonneg _)
      _ ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  change min 1 b * ‖x‖ ^ 2 ≤ inner ℝ (x + (b-1) • G x) x
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  by_cases hb : 1 ≤ b
  · rw [min_eq_left hb]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (hG x)]
  · rw [min_eq_right (le_of_not_ge hb)]
    nlinarith [mul_le_mul_of_nonpos_left hupper (by linarith : b-1 ≤ 0)]

theorem resolventShift_bijective (G : H →L[ℝ] H)
    (hG : ∀ x, 0 ≤ inner ℝ (G x) x) (hGn : ‖G‖ ≤ 1)
    {b : ℝ} (hb : 0 < b) : Function.Bijective (resolventShift G b) := by
  let B : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ).comp (resolventShift G b)
  have hB : IsCoercive B := by
    refine ⟨min 1 b, lt_min zero_lt_one hb, ?_⟩
    intro x
    change min 1 b * ‖x‖ * ‖x‖ ≤ inner ℝ (resolventShift G b x) x
    simpa only [pow_two, mul_assoc] using resolventShift_inner_lower G hG hGn b x
  have he : hB.continuousLinearEquivOfBilin.toContinuousLinearMap =
      resolventShift G b := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    exact hB.continuousLinearEquivOfBilin_apply x y
  rw [← he]
  exact hB.continuousLinearEquivOfBilin.bijective

def positiveResolventShiftEquiv (G : H →L[ℝ] H)
    (hG : ∀ x, 0 ≤ inner ℝ (G x) x) (hGn : ‖G‖ ≤ 1)
    {b : ℝ} (hb : 0 < b) : H ≃L[ℝ] H :=
  ContinuousLinearEquiv.ofBijective (resolventShift G b)
    (LinearMap.ker_eq_bot.mpr (resolventShift_bijective G hG hGn hb).1)
    (LinearMap.range_eq_top.mpr (resolventShift_bijective G hG hGn hb).2)

omit [CompleteSpace H] in
theorem resolventShift_inverse_bound (G : H →L[ℝ] H)
    (hG : ∀ x, 0 ≤ inner ℝ (G x) x) (hGn : ‖G‖ ≤ 1)
    {b : ℝ} (hb : 0 < b) (x : H) :
    ‖x‖ ≤ (min 1 b)⁻¹ * ‖resolventShift G b x‖ := by
  have hm : 0 < min 1 b := lt_min zero_lt_one hb
  by_cases hx : x = 0
  · simp [hx]
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hi := (resolventShift_inner_lower G hG hGn b x).trans
    (real_inner_le_norm (resolventShift G b x) x)
  have hbnd : min 1 b * ‖x‖ ≤ ‖resolventShift G b x‖ := by
    apply (mul_le_mul_iff_left₀ hx0).mp
    nlinarith [hi]
  simpa only [← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul] using
    mul_le_mul_of_nonneg_left hbnd (inv_pos.mpr hm).le


end PDELib.Operators.PositiveResolvent
