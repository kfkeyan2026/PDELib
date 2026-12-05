module

public import PDELibNext.Elliptic.DirichletDilation
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Perturbation expansion of the physical first Dirichlet value / 伸缩扰动的一阶展开 -/
@[expose] public noncomputable section
open Set Filter
open scoped Pointwise Topology
namespace PDELib.Elliptic.DirichletDilation
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Derivative of the first Rayleigh value along positive domain dilations. -/
theorem hasDerivAt_principal_dilate (h : IsOpen Ω) (hne : Ω.Nonempty) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => principal (t • Ω)) (-2*principal Ω/r^3) r := by
  have H := (hasDerivAt_const r (principal Ω)).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr.ne')
  have D : HasDerivAt (fun t : ℝ => principal Ω/t^2) (-2*principal Ω/r^3) r := by
    apply H.congr_deriv
    dsimp
    field_simp
    ring
  exact D.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hr] with t ht using principal_dilate h hne ht)

/-- Exact remainder after the linear eigenvalue correction. -/
theorem principal_dilate_remainder (h : IsOpen Ω) (hne : Ω.Nonempty)
    {ε : ℝ} (hε : 0 < 1 + ε) :
    principal ((1+ε) • Ω) - (principal Ω - 2*principal Ω*ε) =
      principal Ω * ε^2 * (3+2*ε) / (1+ε)^2 := by
  rw [principal_dilate h hne hε]
  field_simp
  ring

/-- Uniform quadratic error for signed perturbations of radius at most 1/2. -/
theorem abs_principal_dilate_remainder_le (h : IsOpen Ω) (hne : Ω.Nonempty)
    {ε : ℝ} (hε : |ε| ≤ 1/2) :
    |principal ((1+ε) • Ω) - (principal Ω - 2*principal Ω*ε)| ≤ 16*|principal Ω| * ε^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hε
  have hp : 0 < 1 + ε := by linarith
  have hs : (1/2 : ℝ)^2 ≤ (1+ε)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hfactor : |3+2*ε| / (1+ε)^2 ≤ 16 := by
    rw [abs_of_nonneg (by linarith), div_le_iff₀ (sq_pos_of_pos hp)]
    nlinarith
  rw [principal_dilate_remainder h hne hp,abs_div,abs_mul,abs_mul,
    abs_of_nonneg (sq_nonneg ε),abs_of_nonneg (sq_nonneg (1+ε))]
  calc
    _ = (|principal Ω| * ε^2) * (|3+2*ε| / (1+ε)^2) := by ring
    _ ≤ (|principal Ω| * ε^2)*16 := mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = _ := by ring

/-- Actual weak eigenfunctions for every positive dilation of a bounded domain,
with the eigenvalue given explicitly in terms of the original shape. -/
theorem exists_weakMode_dilate (h : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (hd : 2 < (d : ℝ)) {r : ℝ} (hr : 0 < r) :
    ∃ u : PDELib.FunctionSpaces.Sobolev.H10 (h.smul₀ hr.ne'),
      PDELib.FunctionSpaces.Sobolev.H10.toL2 (h.smul₀ hr.ne') u ≠ 0 ∧
      PDELib.Elliptic.DirichletSpectrum.WeakMode (h.smul₀ hr.ne') (principal Ω/r^2) u := by
  rw [← principal_dilate h hne hr]
  exact (principal_weakMode (h.smul₀ hr.ne') (hb.smul₀ r) hd (hne.image (fun x => r • x))).2

/-- The ball of radius r has the first value of the unit ball divided by r². -/
theorem principal_ball {r : ℝ} (hr : 0 < r) :
    principal (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
      principal (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)/r^2 := by
  rw [← smul_unitBall_of_pos hr]
  exact principal_dilate Metric.isOpen_ball (Metric.nonempty_ball.mpr zero_lt_one) hr

end PDELib.Elliptic.DirichletDilation
