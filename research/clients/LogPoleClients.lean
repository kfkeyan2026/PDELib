import PDELibNextR59.Planar.LogPoleFlux
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Private PDELib research client. Two distinct logarithmic Green fields,
one with the smooth nonconstant harmonic correction x=r cos(t). -/
noncomputable section
open Filter MeasureTheory Real
open scoped Topology
open PDELibNextR59.Planar.LogPoleFlux

namespace PDELibNextR59.Planar.LogPoleClients

def cartesianX (r t : ℝ) : ℝ := r * Real.cos t

theorem radial_x (r t : ℝ) : radial cartesianX r t = Real.cos t := by
  simpa only [radial, cartesianX, one_mul, id_eq] using
    ((hasDerivAt_id r).mul_const (Real.cos t)).deriv

theorem angular_x (r t : ℝ) : angular cartesianX r t = r * (-Real.sin t) := by
  exact ((Real.hasDerivAt_cos t).const_mul r).deriv

theorem x_regular (R : ℝ) : RegularTrace cartesianX R 1 where
  dr r _ _ t := ((hasDerivAt_id r).mul_const (Real.cos t)).differentiableAt
  dt r _ _ t := ((Real.hasDerivAt_cos t).const_mul r).differentiableAt
  radial_cont r _ _ := by simpa only [funext (radial_x r)] using Real.continuous_cos
  angular_cont r _ _ := by
    rw [show angular cartesianX r = (fun t => r * -Real.sin t) from funext (angular_x r)]
    fun_prop
  radial_bound r _ _ t := by rw [radial_x]; exact Real.abs_cos_le_one _
  angular_bound r hr _ t := by
    rw [angular_x, abs_mul, abs_neg, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) hr.le

theorem zero_regular (R : ℝ) : RegularTrace (fun _ _ => 0) R 1 where
  dr _ _ _ _ := differentiableAt_const _
  dt _ _ _ := differentiable_const _
  radial_cont r _ _ := by
    rw [show radial (fun _ _ => 0) r = (fun _ => 0) from funext fun t => by simp [radial]]
    exact continuous_const
  angular_cont r _ _ := by
    rw [show angular (fun _ _ => 0) r = (fun _ => 0) from funext fun t => by simp [angular]]
    exact continuous_const
  radial_bound _ _ _ _ := by simp [radial]
  angular_bound _ hr _ _ := by simp [angular, hr.le]

/-- Two actual harmonic functions on a punctured disk. The affine correction
changes the pointwise stress; its cosine mode integrates to zero on every circle. -/
theorem affine_pole_exact (m n : ℝ) {r : ℝ} (hr : 0 < r) :
    flux (withPole m cartesianX) (withPole n (fun _ _ => 0)) r = m*n/(2*Real.pi) := by
  have eqn (t : ℝ) : density (withPole m cartesianX) (withPole n (fun _ _ => 0)) r t =
      coefficient m * coefficient n + (-r * coefficient n) * Real.cos t := by
    rw [density_withPole (x_regular (r+1)) (zero_regular (r+1)) hr (by linarith) t, radial_x]
    simp only [radial, angular, deriv_const, mul_zero, sub_zero, add_zero]
    ring
  unfold flux
  simp_rw [eqn]
  have hi1 : IntervalIntegrable (fun _ : ℝ => coefficient m * coefficient n) volume (-Real.pi) Real.pi :=
    continuous_const.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ => (-r * coefficient n) * Real.cos t) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul (-r * coefficient n) Real.cos, integral_cos, Real.sin_pi, Real.sin_neg, Real.sin_pi,
    intervalIntegral.integral_const]
  simp only [neg_zero, sub_zero, mul_zero, add_zero, smul_eq_mul, coefficient]
  field_simp [Real.pi_ne_zero]
  ring

theorem distinct_green_fields :
    ∀ r : ℝ, 0 < r →
      flux (withPole (2*Real.pi) cartesianX) (withPole (6*Real.pi) (fun _ _ => 0)) r =
        6*Real.pi := by
  intro r hr
  rw [affine_pole_exact _ _ hr]
  field_simp [Real.pi_ne_zero]

end PDELibNextR59.Planar.LogPoleClients
