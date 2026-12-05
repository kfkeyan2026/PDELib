module
public import PDELibNextR2.Variational.CriticalDirichletThreshold

/-! A three-dimensional critical Palais–Smale criterion in terms of the PDE's
tested residual and the variational action. The weak limit is assumed to solve
the critical equation. 三维临界变分能级下的强紧性判据。 -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open PDELib.FunctionSpaces.Sobolev
namespace PDELib.Variational.CriticalDirichletThreshold
variable {Ω : Set Point}

def action (hΩ : IsOpen Ω) (u : H10 hΩ) : ℝ := form hΩ u u / 2 - mass hΩ u / 6

/-- Testing term for `−Δu = |u|⁴u`. -/
def nonlinear (hΩ : IsOpen Ω) (u z : H10 hΩ) : ℝ :=
  ∫ x in Ω, |H10.toL2 hΩ u x|^4 * H10.toL2 hΩ u x * H10.toL2 hΩ z x

theorem nonlinear_self (hΩ : IsOpen Ω) (u : H10 hΩ) : nonlinear hΩ u u = mass hΩ u := by
  apply integral_congr_ae
  filter_upwards with x
  let a := H10.toL2 hΩ u x
  change |a|^4*a*a = |a|^6
  calc
    _ = |a|^4*a^2 := by ring
    _ = |a|^4*|a|^2 := by rw [sq_abs]
    _ = _ := by ring

/-- A Palais–Smale sequence at action level c converges strongly to its
given weak critical limit if `3 c ‖j‖³ < 1`. The gradient norm is bounded,
values converge a.e., and the residual vanishes uniformly on unit-energy tests. -/
theorem strong_at_critical_action (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : ℕ → H10 hΩ} {v : H10 hΩ} (B : ℝ≥0)
    (hB : ∀ n, form hΩ (u n) (u n) ≤ (B:ℝ)^2)
    (hae : ∀ᵐ x ∂volume.restrict Ω,
      Tendsto (fun n => H10.toL2 hΩ (u n) x) atTop (𝓝 (H10.toL2 hΩ v x)))
    (hw : ∀ z : H10 hΩ, Tendsto (fun n => form hΩ (u n) z) atTop (𝓝 (form hΩ v z)))
    {c : ℝ} (hc : Tendsto (fun n => action hΩ (u n)) atTop (𝓝 c))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδpos : ∀ n, 0 ≤ δ n)
    (hps : ∀ n (z : H10 hΩ), |form hΩ (u n) z - nonlinear hΩ (u n) z| ≤
      δ n * Real.sqrt (form hΩ z z))
    (hv : ∀ z : H10 hΩ, form hΩ v z = nonlinear hΩ v z)
    (hsmall : ‖inclusion hΩ hb‖^3*(3*c) < 1) : Tendsto u atTop (𝓝 v) := by
  have bal : Tendsto (fun n => form hΩ (u n) (u n) - mass hΩ (u n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) (by simpa using hδ.mul_const (B:ℝ))
    rw [Real.norm_eq_abs,← nonlinear_self]
    exact (hps n (u n)).trans (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt (hB n)).trans_eq (Real.sqrt_sq B.coe_nonneg)) (hδpos n))
  have total : Tendsto (fun n => form hΩ (u n) (u n)) atTop (𝓝 (3*c)) := by
    have h := (hc.const_mul 3).sub (bal.div_const 2)
    simp only [zero_div,sub_zero] at h
    exact h.congr fun n => by dsimp [action]; ring
  exact strong_below hΩ hb B hB hae hw total bal ((hv v).trans (nonlinear_self hΩ v)) hsmall

end PDELib.Variational.CriticalDirichletThreshold
