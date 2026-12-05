module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Tactic

/-! The right boundary layer of the steady convection–diffusion equation
`-ε u'' + u' = 0` on the unit interval, with boundary values zero and one. 
对一维奇异摄动边值问题求内外极限及含指数边界层的误差。
-/
@[expose] public section
noncomputable section
open Set Real Filter
open scoped Topology

namespace PDELib.Examples.SingularBoundaryLayer

/-- Exact solution written in coordinates centered at the outflow boundary. -/
def solution (ε x : ℝ) : ℝ :=
  (exp ((x - 1) / ε) - exp (-1 / ε)) / (1 - exp (-1 / ε))

private theorem denominator_pos {ε : ℝ} (hε : 0 < ε) : 0 < 1 - exp (-1 / ε) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hε))

theorem boundary_values {ε : ℝ} (hε : 0 < ε) :
    solution ε 0 = 0 ∧ solution ε 1 = 1 := by
  simp [solution, (denominator_pos hε).ne']

private theorem solution_derivative (ε x : ℝ) :
    HasDerivAt (solution ε) (exp ((x-1)/ε) * (1/ε) / (1-exp (-1/ε))) x := by
  have h : HasDerivAt (fun y : ℝ => (y-1)/ε) (1/ε) x := ((hasDerivAt_id x).sub_const 1).div_const ε
  exact (h.exp.sub_const _).div_const _

/-- The exact solution satisfies the equation in classical derivatives. -/
theorem satisfies_equation {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    -ε * deriv (deriv (solution ε)) x + deriv (solution ε) x = 0 := by
  have h : HasDerivAt (fun y : ℝ => (y-1)/ε) (1/ε) x := ((hasDerivAt_id x).sub_const 1).div_const ε
  have hd : deriv (solution ε) = fun y => exp ((y-1)/ε) * (1/ε) / (1-exp (-1/ε)) :=
    funext (fun y => (solution_derivative ε y).deriv)
  rw [hd, ((h.exp.mul_const (1/ε)).div_const (1-exp (-1/ε))).deriv]
  field_simp [hε.ne', (denominator_pos hε).ne']
  ring

private theorem exponential_limit {c : ℝ} (hc : c < 0) :
    Tendsto (fun ε : ℝ => exp (c/ε)) (𝓝[>] 0) (𝓝 0) := by
  simpa [Function.comp_def, div_eq_mul_inv] using
    tendsto_exp_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hc)

/-- Interior values converge to the incoming boundary value as diffusion vanishes. -/
theorem interior_limit {x : ℝ} (hx : x < 1) :
    Tendsto (fun ε => solution ε x) (𝓝[>] 0) (𝓝 0) := by
  have h := exponential_limit (c := -1) (by norm_num)
  simpa [solution, Pi.div_def] using ((exponential_limit (sub_neg.mpr hx)).sub h).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub h) (by norm_num : (1:ℝ) - 0 ≠ 0)

/-- At inward distance εt from the outflow endpoint the limiting profile is exp(-t). -/
theorem stretched_limit (t : ℝ) :
    Tendsto (fun ε => solution ε (1-ε*t)) (𝓝[>] 0) (𝓝 (exp (-t))) := by
  have h := exponential_limit (c := -1) (by norm_num)
  have hprofile : Tendsto (fun ε : ℝ => (exp (-t) - exp (-1/ε))/(1-exp (-1/ε)))
      (𝓝[>] 0) (𝓝 (exp (-t))) := by
    simpa [Pi.div_def] using ((tendsto_const_nhds (x := exp (-t))).sub h).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub h) (by norm_num : (1:ℝ) - 0 ≠ 0)
  apply hprofile.congr'
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have he : (1-ε*t-1)/ε = -t := by field_simp; ring
  simp only [solution,he]

/-- Convergence to zero is uniform on every closed interior strip [0,r], r < 1. -/
theorem interior_uniform_limit {r : ℝ} (hr : r < 1) :
    TendstoUniformlyOn solution (fun _ => 0) (𝓝[>] (0:ℝ)) (Icc 0 r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have ht := (interior_limit hr).eventually_lt (tendsto_const_nhds (x := δ)) hδ
  filter_upwards [ht, self_mem_nhdsWithin] with ε hsmall (hε : 0 < ε)
  intro x hx
  have hd := (denominator_pos hε).le
  have hlo : 0 ≤ solution ε x := by
    apply div_nonneg _ hd
    apply sub_nonneg.mpr (exp_le_exp.mpr (div_le_div_of_nonneg_right _ hε.le))
    linarith [hx.1]
  have hhi : solution ε x ≤ solution ε r := by
    apply div_le_div_of_nonneg_right _ hd
    apply sub_le_sub_right (exp_le_exp.mpr (div_le_div_of_nonneg_right _ hε.le)) _
    linarith [hx.2]
  simpa [Real.dist_eq, abs_of_nonneg hlo, abs_neg] using hhi.trans_lt hsmall

/-- The stretched exponential approximates the exact solution on the entire interval.
The bound is attained at the inflow boundary x = 0. -/
theorem composite_error {ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Icc 0 1) :
    |solution ε x - exp ((x-1)/ε)| ≤ exp (-1/ε) := by
  let b := exp (-1/ε)
  let w := exp ((x-1)/ε)
  have hd : 0 < 1-b := denominator_pos hε
  have hb : 0 ≤ b := (exp_pos _).le
  have hw₀ : b ≤ w := by
    apply exp_le_exp.mpr (div_le_div_of_nonneg_right _ hε.le)
    linarith [hx.1]
  have hw₁ : w ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) hε.le)
  change |(w-b)/(1-b)-w| ≤ b
  have hu : (w-b)/(1-b) ≤ w := (div_le_iff₀ hd).mpr (by nlinarith [mul_nonneg hb (sub_nonneg.mpr hw₁)])
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  have hl : w-b ≤ (w-b)/(1-b) := (le_div_iff₀ hd).mpr (by nlinarith [mul_nonneg hb (sub_nonneg.mpr hw₀)])
  linarith

end PDELib.Examples.SingularBoundaryLayer
