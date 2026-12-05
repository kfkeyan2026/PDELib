module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic

/-! A positive subcritical Dirichlet solution on every bounded interval.
The quartic oscillator is parametrized by its energy integral, then rescaled.
The first-order weak equation holds for all absolutely continuous tests with zero
endpoint data. The common Dirichlet and quartic energy integrals are strictly positive. 
在任意非退化有界区间内构造满足零边界条件的严格正三次方程解。
-/
public section
noncomputable section
namespace PDELib.Examples.SubcriticalDirichlet
open Set MeasureTheory
open scoped Topology

private def speed (t : ℝ) := Real.sqrt (1 + Real.sin t ^ 2)

private theorem speed_pos (t : ℝ) : 0 < speed t := by unfold speed; positivity

private theorem speed_sq (t : ℝ) : speed t ^ 2 = 1 + Real.sin t ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem speed_deriv (t : ℝ) :
    HasDerivAt speed (Real.sin t * Real.cos t / speed t) t := by
  have h := (((Real.hasDerivAt_sin t).pow 2).const_add 1).sqrt
    (by change 1 + Real.sin t ^ 2 ≠ 0; positivity)
  convert h using 1
  · rfl
  · change Real.sin t * Real.cos t / speed t = 2 * Real.sin t ^ (2-1) * Real.cos t / (2 * speed t)
    field_simp
    ring

private def clock (t : ℝ) : ℝ := ∫ s in 0..t, (speed s)⁻¹

private theorem clock_deriv (t : ℝ) : HasDerivAt clock (speed t)⁻¹ t := by
  have h : Continuous (fun s => (speed s)⁻¹) :=
    (continuous_iff_continuousAt.mpr fun s => (speed_deriv s).continuousAt).inv₀
      (fun s => (speed_pos s).ne')
  exact (h.integral_hasStrictDerivAt 0 t).hasDerivAt

private theorem clock_growth {x y : ℝ} (hxy : x ≤ y) :
    (1/2:ℝ) * (y-x) ≤ clock y - clock x := by
  apply mul_sub_le_image_sub_of_le_deriv (fun t => (clock_deriv t).differentiableAt) _ hxy
  intro t
  rw [(clock_deriv t).deriv, ← one_div]
  apply (le_div_iff₀ (speed_pos t)).2
  nlinarith [speed_sq t, Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t), speed_pos t]

private theorem clock_mono : StrictMono clock := by
  intro x y hxy
  linarith [clock_growth hxy.le]

private theorem clock_onto : Function.Surjective clock := by
  intro y
  have hzero : clock 0 = 0 := by simp [clock]
  let b := 2 * |y|
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hl := clock_growth (show -b ≤ 0 by linarith)
  have hr := clock_growth hb
  have hi : y ∈ Icc (clock (-b)) (clock b) := by
    dsimp [b] at *
    constructor <;> linarith [le_abs_self y, neg_abs_le y]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show -b ≤ b by linarith)
    (show ContinuousOn clock _ from
      (continuous_iff_continuousAt.mpr fun t => (clock_deriv t).continuousAt).continuousOn) hi
  exact ⟨x,hx⟩

private def clockIso : ℝ ≃o ℝ := clock_mono.orderIsoOfSurjective clock clock_onto

private theorem phase_deriv (x : ℝ) :
    HasDerivAt clockIso.symm (speed (clockIso.symm x)) x := by
  have h := HasDerivAt.of_local_left_inverse (g := clockIso.symm) (f := clock)
    clockIso.symm.continuous.continuousAt (clock_deriv (clockIso.symm x))
    (inv_ne_zero (speed_pos _).ne') (Filter.Eventually.of_forall clockIso.apply_symm_apply)
  simpa only [inv_inv] using h

private def wave (x : ℝ) : ℝ := Real.sqrt 2 * Real.sin (clockIso.symm x)
private def slope (x : ℝ) : ℝ :=
  Real.sqrt 2 * (Real.cos (clockIso.symm x) * speed (clockIso.symm x))

private theorem wave_deriv (x : ℝ) : HasDerivAt wave (slope x) x :=
  ((Real.hasDerivAt_sin _).comp x (phase_deriv x)).const_mul _

private theorem slope_deriv (x : ℝ) : HasDerivAt slope (-(wave x)^3) x := by
  let t := clockIso.symm x
  have h₁ := (Real.hasDerivAt_cos t).comp x (phase_deriv x)
  have h₂ := (speed_deriv t).comp x (phase_deriv x)
  have h := (h₁.mul h₂).const_mul (Real.sqrt 2)
  convert h using 1
  · rfl
  change -(Real.sqrt 2 * Real.sin t)^3 =
    Real.sqrt 2 * ((-Real.sin t * speed t) * speed t +
      Real.cos t * (Real.sin t * Real.cos t / speed t * speed t))
  rw [div_mul_cancel₀ _ (speed_pos t).ne']
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have htrig := Real.sin_sq_add_cos_sq t
  linear_combination
    -Real.sqrt 2 * (Real.sin t)^3 * hs +
    Real.sqrt 2 * Real.sin t * (speed_sq t) -
    Real.sqrt 2 * Real.sin t * htrig

/-- The focusing cubic Emden--Fowler Dirichlet problem in one space dimension
admits a strictly positive classical solution on every bounded interval.
The weak equation is stated for all C¹ tests with zero endpoint data. -/
theorem exists_positive_weak (a b : ℝ) (hab : a < b) :
    ∃ u : ℝ → ℝ, u a = 0 ∧ u b = 0 ∧
      (∀ x ∈ Ioo a b, 0 < u x) ∧
      (∀ x, HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (-(u x)^3) x) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ a = 0 → φ b = 0 →
        (∫ x in a..b, deriv u x * deriv φ x) = ∫ x in a..b, u x ^ 3 * φ x := by
  let L := clockIso Real.pi
  have hz : clockIso 0 = 0 := by change clock 0 = 0; simp [clock]
  have hL : 0 < L := hz ▸ clockIso.strictMono Real.pi_pos
  let c := L/(b-a)
  have hc : 0 < c := div_pos hL (sub_pos.mpr hab)
  have hcb : c*(b-a) = L := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  let y (x : ℝ) := c*(x-a)
  let u (x : ℝ) := c*wave (y x)
  have dy (x : ℝ) : HasDerivAt y c x := by
    simpa [y] using ((hasDerivAt_id x).sub_const a).const_mul c
  have du (x : ℝ) : HasDerivAt u (c^2 * slope (y x)) x := by
    convert ((wave_deriv _).comp x (dy x)).const_mul c using 1
    · rfl
    ring
  have du' : deriv u = fun x => c^2 * slope (y x) := funext fun x => (du x).deriv
  have ddu (x : ℝ) : HasDerivAt (deriv u) (-(u x)^3) x := by
    rw [du']
    convert ((slope_deriv _).comp x (dy x)).const_mul (c^2) using 1
    · rfl
    dsimp only [u]
    ring
  have hza : clockIso.symm 0 = 0 := clockIso.symm_apply_eq.mpr hz.symm
  refine ⟨u, by simp [u,wave,y,hza], by simp [u,wave,y,hcb,L], ?_, ?_, ?_⟩
  · intro x hx
    have hy₁ : clockIso 0 < y x := by rw [hz]; exact mul_pos hc (sub_pos.mpr hx.1)
    have hy₂ : y x < clockIso Real.pi := by
      change c*(x-a) < L
      rw [← hcb]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right hx.2 _) hc
    have ht₁ : 0 < clockIso.symm (y x) := (clockIso.lt_symm_apply).mpr hy₁
    have ht₂ : clockIso.symm (y x) < Real.pi := (clockIso.symm_apply_lt).mpr hy₂
    exact mul_pos hc (mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi ht₁ ht₂))
  · intro x
    exact ⟨(du x).differentiableAt.hasDerivAt, ddu x⟩
  · intro φ hφ hφa hφb
    have hφ' := hφ.differentiable (by norm_num)
    have hcφ := hφ.continuous_deriv (by norm_num)
    have hcu : Continuous u := continuous_iff_continuousAt.mpr fun x => (du x).continuousAt
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => ddu x) (fun x _ => (hφ' x).hasDerivAt)
      ((hcu.pow 3).neg.intervalIntegrable a b) (hcφ.intervalIntegrable a b)
    simpa only [hφa,hφb,mul_zero,sub_zero,zero_sub,neg_mul,intervalIntegral.integral_neg,
      neg_neg] using h
/-- Finite-energy form of the interval benchmark. The test class includes every
one-dimensional zero-trace Sobolev test in its absolutely continuous representative.
Testing with the solution itself identifies the positive Dirichlet and quartic integrals. -/
theorem exists_positive_energy_solution (a b : ℝ) (hab : a < b) :
    ∃ u : ℝ → ℝ, u a = 0 ∧ u b = 0 ∧ (∀ x ∈ Ioo a b, 0 < u x) ∧
      ContDiff ℝ 1 u ∧
      (∀ x, HasDerivAt (deriv u) (-(u x)^3) x) ∧
      IntervalIntegrable (fun x => deriv u x ^ 2) volume a b ∧
      IntervalIntegrable (fun x => u x ^ 4) volume a b ∧
      0 < (∫ x in a..b, deriv u x ^ 2) ∧
      (∫ x in a..b, deriv u x ^ 2) = (∫ x in a..b, u x ^ 4) ∧
      ∀ φ : ℝ → ℝ, AbsolutelyContinuousOnInterval φ a b → φ a = 0 → φ b = 0 →
        (∫ x in a..b, deriv u x * deriv φ x) = ∫ x in a..b, u x ^ 3 * φ x := by
  obtain ⟨u, ha, hb, hpos, hode, hweak⟩ := exists_positive_weak a b hab
  have hu : Differentiable ℝ u := fun x => (hode x).1.differentiableAt
  have hu' : Differentiable ℝ (deriv u) := fun x => (hode x).2.differentiableAt
  have hu'' : deriv (deriv u) = fun x => -(u x)^3 := funext fun x => (hode x).2.deriv
  have hc : ContDiff ℝ 1 u := contDiff_one_iff_deriv.mpr ⟨hu, hu'.continuous⟩
  have hc' : ContDiff ℝ 1 (deriv u) := contDiff_one_iff_deriv.mpr
    ⟨hu', hu'' ▸ (hu.continuous.pow 3).neg⟩
  have hint : IntervalIntegrable (fun x => u x ^ 4) volume a b :=
    (hu.continuous.pow 4).intervalIntegrable a b
  have hbalance : (∫ x in a..b, deriv u x ^ 2) = ∫ x in a..b, u x ^ 4 := by
    simpa only [sq, pow_succ (u _) 3] using hweak u hc ha hb
  have hstrict := intervalIntegral.intervalIntegral_pos_of_pos_on hint
    (fun x hx => pow_pos (hpos x hx) 4) hab
  refine ⟨u, ha, hb, hpos, hc, fun x => (hode x).2,
    (hu'.continuous.pow 2).intervalIntegrable a b, hint, hbalance ▸ hstrict, hbalance, ?_⟩
  intro φ hφ hφa hφb
  have h := hc'.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hφ
  simpa only [hu'', hφa, hφb, mul_zero, sub_zero, zero_sub, neg_mul,
    intervalIntegral.integral_neg, neg_neg] using h

end PDELib.Examples.SubcriticalDirichlet
