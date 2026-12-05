import PDELibNextR7.Nonlinear.ExponentialCorrection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Nonconstant, nonzero clients of the exponential correction estimates.
Original private PDELib proof. mathlib provides sine, exponential, and Banach APIs.
The final example uses the identity linear map and is explicitly a nonlinear
functional-equation client, not a substitute for an elliptic inverse theorem. -/
noncomputable section
open Real Set BoundedContinuousFunction
namespace PDELibNextR7.Nonlinear.Exponential.Examples

def coefficient : (ℝ × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (2+Real.sin x.1)/4)
    ((continuous_const.add (Real.continuous_sin.comp continuous_fst)).div_const 4)
    (3/4) (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [Real.neg_one_le_sin x.1] : 0≤(2+Real.sin x.1)/4)]
      linarith [Real.sin_le_one x.1])

@[simp] theorem coefficient_apply (x : ℝ × ℝ) : coefficient x=(2+Real.sin x.1)/4 := rfl

theorem coefficient_norm : ‖coefficient‖≤3/4 := by
  apply (BoundedContinuousFunction.norm_le (by norm_num : (0:ℝ)≤3/4)).2
  intro x
  change ‖(2+Real.sin x.1)/4‖≤3/4
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [Real.neg_one_le_sin x.1] : 0≤(2+Real.sin x.1)/4)]
  linarith [Real.sin_le_one x.1]

theorem coefficient_positive (x : ℝ × ℝ) : 0<coefficient x := by
  change 0<(2+Real.sin x.1)/4
  linarith [Real.neg_one_le_sin x.1]

theorem coefficient_nonconstant : coefficient (0,0)≠coefficient (Real.pi/2,0) := by
  norm_num [coefficient_apply]

def residual : (ℝ × ℝ) →ᵇ ℝ := (1/16:ℝ) • coefficient

theorem residual_norm : ‖residual‖≤3/64 := by
  rw [residual,norm_smul,Real.norm_eq_abs]
  norm_num
  linarith [coefficient_norm]

/-- The solution is positive and nonzero at the origin. Thus the fixed-point
theorem is exercised with a genuine nonlinear correction and a spatial coefficient. -/
theorem nonzero_correction :
    ∃ v : (ℝ × ℝ) →ᵇ ℝ, ‖v‖≤1/8 ∧ 0<v (0,0) ∧
      (∀ x, v x=residual x+coefficient x*remainder (v x)) ∧
      (∀ x, residual x≤v x) := by
  have hL : ‖ContinuousLinearMap.id ℝ ((ℝ × ℝ) →ᵇ ℝ)‖*
      ‖coefficient‖*Real.exp 1*(1/8:ℝ)≤1/2 := by
    have H := ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=((ℝ × ℝ) →ᵇ ℝ))
    have A := mul_le_mul_of_nonneg_right H (norm_nonneg coefficient)
    have B := mul_le_mul_of_nonneg_right (A.trans (by simpa using coefficient_norm)) (Real.exp_pos 1).le
    nlinarith [Real.exp_one_lt_three]
  obtain ⟨v,hv,E,_unique⟩ := exists_unique_correction (θ:=(1/8:ℝ))
    (by norm_num) (by norm_num) (ContinuousLinearMap.id ℝ ((ℝ × ℝ) →ᵇ ℝ))
    coefficient residual hL (by linarith [residual_norm])
  have P : ∀ x, v x=residual x+coefficient x*remainder (v x) := by
    intro x
    exact congrArg (fun f : (ℝ × ℝ) →ᵇ ℝ => f x) E
  have lower (x : ℝ × ℝ) : residual x≤v x := by
    rw [P x]
    exact le_add_of_nonneg_right (mul_nonneg (coefficient_positive x).le (remainder_nonneg _))
  refine ⟨v,hv,?_,P,lower⟩
  have H := lower (0,0)
  norm_num [residual,coefficient_apply] at H
  linarith

end PDELibNextR7.Nonlinear.Exponential.Examples
