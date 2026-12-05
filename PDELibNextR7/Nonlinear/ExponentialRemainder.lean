import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic

/-! Exponential Taylor remainder for the scalar Liouville correction.
Original private PDELib research proofs. The derivative, mean-value theorem, and
bounded-continuous-function APIs are from mathlib (Lean community, Apache-2.0).
The estimates are in the unweighted perturbation variable; the physical coefficient
is retained explicitly. They do not assert an elliptic inverse estimate. -/
noncomputable section
open Real Set
namespace PDELibNextR7.Nonlinear.Exponential

def remainder (v : ℝ) : ℝ := Real.exp v-1-v
def slope (v : ℝ) : ℝ := Real.exp v-1

@[simp] theorem remainder_zero : remainder 0=0 := by simp [remainder]

theorem remainder_deriv (v : ℝ) : HasDerivAt remainder (slope v) v := by
  convert ((Real.hasDerivAt_exp v).sub_const 1).sub (hasDerivAt_id v) using 1 <;> rfl

theorem slope_deriv (v : ℝ) : HasDerivAt slope (Real.exp v) v :=
  (Real.hasDerivAt_exp v).sub_const 1

theorem slope_bound {v : ℝ} (hv : |v|≤1) : |slope v|≤Real.exp 1*|v| := by
  have H := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=slope) (f':=Real.exp) (s:=Icc (-1:ℝ) 1)
    (fun x _ => (slope_deriv x).hasDerivWithinAt)
    (fun x hx => by simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos x)] using Real.exp_le_exp.mpr hx.2)
    (x:=(0:ℝ)) (y:=v) (by norm_num) (abs_le.mp hv)
  simpa [slope,Real.norm_eq_abs] using H

theorem remainder_difference {θ v w : ℝ} (_hθ : 0≤θ) (hθ1 : θ≤1)
    (hv : |v|≤θ) (hw : |w|≤θ) :
    |remainder v-remainder w|≤(Real.exp 1*θ)*|v-w| := by
  have H := (convex_Icc (-θ) θ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=remainder) (f':=slope) (s:=Icc (-θ) θ)
    (fun x _ => (remainder_deriv x).hasDerivWithinAt)
    (fun x hx => by
      have A := abs_le.mpr hx
      exact (show ‖slope x‖≤Real.exp 1*|x| by
        simpa only [Real.norm_eq_abs] using slope_bound (A.trans hθ1)).trans
        (mul_le_mul_of_nonneg_left A (Real.exp_pos 1).le))
    (x:=w) (y:=v) (abs_le.mp hw) (abs_le.mp hv)
  simpa only [Real.norm_eq_abs] using H

theorem remainder_quadratic {v : ℝ} (hv : |v|≤1) :
    |remainder v|≤Real.exp 1*|v|^2 := by
  have H := remainder_difference (θ:=|v|) (v:=v) (w:=0)
    (abs_nonneg v) hv (le_refl _) (by simp)
  simpa [pow_two,mul_assoc] using H

theorem remainder_nonneg (v : ℝ) : 0≤remainder v := by
  have H := Real.add_one_le_exp v
  unfold remainder
  linarith

/-- The coefficient of the nonlinear remainder is exactly the same coefficient
as that of the zeroth-order term in the linearized PDE. -/
theorem physical_remainder (lam U v : ℝ) :
    lam*Real.exp (U+v)-lam*Real.exp U-(lam*Real.exp U)*v =
      (lam*Real.exp U)*remainder v := by
  rw [Real.exp_add]
  unfold remainder
  ring

theorem physical_quadratic (lam U : ℝ) {v : ℝ} (hv : |v|≤1) :
    |lam*Real.exp (U+v)-lam*Real.exp U-(lam*Real.exp U)*v|≤
      |lam*Real.exp U| *Real.exp 1*|v|^2 := by
  rw [physical_remainder,abs_mul]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (remainder_quadratic hv) (abs_nonneg (lam*Real.exp U))

/-- Algebraic PDE residual decomposition. Here `dU` and `dv` are to be instantiated
by the actual Laplacians. The residual is `ΔU + lam exp U`, so the correction equation
has the sign `Δv + lam exp(U) v = -residual - lam exp(U) remainder(v)`. -/
theorem residual_decomposition (lam U v dU dv : ℝ) :
    (dU+dv)+lam*Real.exp (U+v) =
      (dU+lam*Real.exp U)+(dv+(lam*Real.exp U)*v)+
        (lam*Real.exp U)*remainder v := by
  rw [Real.exp_add]
  unfold remainder
  ring

end PDELibNextR7.Nonlinear.Exponential
