import LogPoleClients
import PDELibNextR59.Planar.CartesianJet

/-! Private PDELib tests with actual harmonic Green profiles on a punctured
disk and a symmetric regular kernel. Mathlib provides the trigonometric
identities and derivatives. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
open PDELibNextR59.Planar.LogPoleFlux
open PDELibNextR59.Planar.LogPoleClients
open PDELibNextR59.Planar.TranslationFlux
namespace PDELibNextR59.Planar.TranslationClients

/-- For h(x,y)=x, the Cartesian x derivative reconstructed on the circle is one. -/
theorem affine_jet (r t : ℝ) (hr : 0 < r) : jet xDir cartesianX r t = 1 := by
  simp only [jet, tangential, xDir, radial_x, angular_x]
  field_simp [hr.ne']
  linear_combination Real.cos_sq_add_sin_sq t

/-- The affine correction in only the first Green field creates a nonzero force.
This holds on every circle and uses two arbitrary logarithmic coefficients. -/
theorem affine_translation (m n : ℝ) {r : ℝ} (hr : 0 < r) :
    integral xDir (withPole m cartesianX) (withPole n (fun _ _ => 0)) r = -n := by
  have f (t : ℝ) : TranslationFlux.density xDir (withPole m cartesianX)
      (withPole n (fun _ _ => 0)) r t =
      (coefficient m * coefficient n / r) * Real.cos t + (-coefficient n) := by
    rw [density_expansion (x_regular (r+1)) (zero_regular (r+1)) hr (by linarith) xDir t, affine_jet r t hr]
    simp [jet, tangential, regularStress, xDir, radial, angular]
    ring
  unfold TranslationFlux.integral
  simp_rw [f]
  have c : Continuous (fun t => (coefficient m * coefficient n / r) * Real.cos t) :=
    Real.continuous_cos.const_mul _
  rw [intervalIntegral.integral_add (c.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_cos, intervalIntegral.integral_const]
  simp only [Real.sin_pi, Real.sin_neg, neg_zero, sub_zero, mul_zero, zero_add, smul_eq_mul, coefficient]
  field_simp [Real.pi_ne_zero]
  ring

theorem unequal_masses_nonzero {r : ℝ} (hr : 0 < r) :
    integral xDir (withPole (2*Real.pi) cartesianX) (withPole (6*Real.pi) (fun _ _ => 0)) r ≠ 0 := by
  rw [affine_translation _ _ hr]
  have := Real.pi_pos
  linarith

/-- A symmetric kernel with degree-two terms, and a nonzero diagonal derivative. -/
theorem quadratic_diagonal :
    deriv (fun t : ℝ => (t+t) + t*t) 0 = 2*deriv (fun t : ℝ => (t+0) + t*0) 0 ∧
    deriv (fun t : ℝ => (t+t) + t*t) 0 = 2 := by
  have h := symmetric_diagonal_deriv (fun x => (x.1+x.2) + x.1*x.2) (by fun_prop)
    (Filter.Eventually.of_forall fun _ => by ring)
  refine ⟨h, ?_⟩
  simpa using h

/-- The nonlinear Cartesian correction x+y² has a nonconstant y gradient on
every circle and a vanishing y jet at the pole. -/
theorem quadratic_cartesian_remainder :
    HasJet yDir (fun r t => (polarPoint r t).1 + (polarPoint r t).2*(polarPoint r t).2) 0 := by
  let F (z : ℝ × ℝ) := z.1 + z.2*z.2
  have result := hasJet_of_contDiffAt Coordinate.y F (by dsimp [F]; fun_prop)
  have dx := hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))
  have dy := hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ))
  have h : HasFDerivAt F _ 0 := dx.add (dy.mul dy)
  have val : fderiv ℝ F 0 Coordinate.y.basis = 0 := by rw [h.fderiv]; simp [Coordinate.basis]
  rw [val] at result
  exact result

end PDELibNextR59.Planar.TranslationClients
