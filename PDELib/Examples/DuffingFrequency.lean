module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

/-! The first Poincaré–Lindstedt frequency correction for the unit-amplitude
Duffing equation. The period is defined by exact quadrature. 
给出 Duffing 振子的周期解、最小正周期和含显式余项的频率展开。
-/
public section
noncomputable section
open Set MeasureTheory Real
open scoped Topology
namespace PDELib.Examples.DuffingFrequency

private def weight (t : ℝ) := (1 + sin t ^ 2) / 2
private def speed (ε t : ℝ) := sqrt (1 + ε * weight t)
private def clock (ε t : ℝ) := ∫ s in 0..t, (speed ε s)⁻¹
/-- Time taken by the exact oscillator to complete a full revolution. -/
def period (ε : ℝ) := clock ε (2*π)
/-- Angular frequency for the unit-amplitude oscillator. -/
def frequency (ε : ℝ) := 2*π / period ε

private theorem weight_range (t : ℝ) : 0 ≤ weight t ∧ weight t ≤ 1 := by
  unfold weight
  constructor <;> nlinarith [sq_nonneg (sin t), sq_nonneg (cos t), sin_sq_add_cos_sq t]

private theorem speed_info {ε : ℝ} (hε : |ε| ≤ 1/2) (t : ℝ) :
    (1:ℝ)/2 ≤ speed ε t ∧ speed ε t ≤ 2 ∧ speed ε t ^ 2 = 1 + ε * weight t := by
  have hd : |ε * weight t| ≤ 1/2 := by
    rw [abs_mul, abs_of_nonneg (weight_range t).1]
    exact (mul_le_mul_of_nonneg_left (weight_range t).2 (abs_nonneg ε)).trans (by simpa using hε)
  obtain ⟨hlo,hhi⟩ := abs_le.mp hd
  have hs : speed ε t ^ 2 = 1 + ε * weight t := sq_sqrt (by linarith)
  have hp : 0 ≤ speed ε t := sqrt_nonneg _
  exact ⟨by nlinarith, by nlinarith, hs⟩

private theorem continuous_integrand {ε : ℝ} (hε : |ε| ≤ 1/2) :
    Continuous (fun t => (speed ε t)⁻¹) := by
  apply Continuous.inv₀
  · unfold speed weight
    fun_prop
  · intro t
    linarith [(speed_info hε t).1]

private theorem speed_derivative {ε : ℝ} (hε : |ε| ≤ 1/2) (t : ℝ) :
    HasDerivAt (speed ε) (ε * sin t * cos t / (2 * speed ε t)) t := by
  have hp : 0 < speed ε t := by linarith [(speed_info hε t).1]
  have hn : 1 + ε * weight t ≠ 0 := by nlinarith [(speed_info hε t).2.2]
  have h := (((((hasDerivAt_sin t).pow 2).const_add 1).div_const 2).const_mul ε).const_add 1
  have hh := h.sqrt hn
  convert hh using 1
  · rfl
  · change ε * sin t * cos t / (2 * speed ε t) =
      ε * (2 * sin t ^ (2-1) * cos t / 2) / (2 * speed ε t)
    ring

private theorem clock_deriv {ε : ℝ} (hε : |ε| ≤ 1/2) (t : ℝ) :
    HasDerivAt (clock ε) (speed ε t)⁻¹ t :=
  ((continuous_integrand hε).integral_hasStrictDerivAt 0 t).hasDerivAt

private theorem clock_growth {ε : ℝ} (hε : |ε| ≤ 1/2) {x y : ℝ} (hxy : x ≤ y) :
    (1/2:ℝ) * (y-x) ≤ clock ε y - clock ε x := by
  apply mul_sub_le_image_sub_of_le_deriv (fun t => (clock_deriv hε t).differentiableAt) _ hxy
  intro t
  rw [(clock_deriv hε t).deriv, ← one_div]
  apply (le_div_iff₀ (by linarith [(speed_info hε t).1])).2
  linarith [(speed_info hε t).2.1]

private theorem clock_zero (ε : ℝ) : clock ε 0 = 0 := by simp [clock]
private theorem clock_mono {ε : ℝ} (hε : |ε| ≤ 1/2) : StrictMono (clock ε) := by
  intro x y hxy
  linarith [clock_growth hε hxy.le]

private theorem clock_onto {ε : ℝ} (hε : |ε| ≤ 1/2) : Function.Surjective (clock ε) := by
  intro y
  let b := 2 * |y|
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hl := clock_growth hε (show -b ≤ 0 by linarith)
  have hr := clock_growth hε hb
  have hi : y ∈ Icc (clock ε (-b)) (clock ε b) := by
    dsimp [b] at *
    constructor <;> linarith [clock_zero ε, le_abs_self y, neg_abs_le y]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show -b ≤ b by linarith)
    (show ContinuousOn (clock ε) _ from
      (continuous_iff_continuousAt.mpr fun t => (clock_deriv hε t).continuousAt).continuousOn) hi
  exact ⟨x,hx⟩

private def phaseIso {ε : ℝ} (hε : |ε| ≤ 1/2) : ℝ ≃o ℝ :=
  (clock_mono hε).orderIsoOfSurjective _ (clock_onto hε)

private theorem clock_period {ε : ℝ} (hε : |ε| ≤ 1/2) (t : ℝ) :
    clock ε (t+2*π) = clock ε t + period ε := by
  let f (s : ℝ) := (speed ε s)⁻¹
  have hshift := intervalIntegral.integral_comp_add_right (a := 0) (b := t) f (2*π)
  have hper (x : ℝ) : f (x+2*π) = f x := by simp [f,speed,weight]
  simp_rw [hper,zero_add] at hshift
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_integrand hε).intervalIntegrable (μ := volume) 0 (2*π))
    ((continuous_integrand hε).intervalIntegrable (μ := volume) (2*π) (t+2*π))
  change (∫ s in 0..t+2*π, f s) = (∫ s in 0..t, f s) + ∫ s in 0..2*π, f s
  rw [hshift]
  exact h.symm.trans (add_comm _ _)

/-- The quadrature gives an exact periodic solution of the nonlinear equation,
starting at zero with positive speed and reaching unit amplitude. Its measured
period is the least strictly positive period. -/
theorem periodic_solution {ε : ℝ} (hε : |ε| ≤ 1/2) :
    0 < period ε ∧ ∃ u : ℝ → ℝ, u 0 = 0 ∧ 0 < deriv u 0 ∧
      (∀ x, |u x| ≤ 1) ∧ (∃ x, u x = 1) ∧ Function.Periodic u (period ε) ∧
      (∀ p : ℝ, 0 < p → Function.Periodic u p → period ε ≤ p) ∧
      ∀ x, HasDerivAt u (deriv u x) x ∧
        HasDerivAt (deriv u) (-u x - ε * u x ^ 3) x := by
  let e := phaseIso hε
  have hz : e 0 = 0 := clock_zero ε
  have hi : e.symm 0 = 0 := e.symm_apply_eq.mpr hz.symm
  have hP (x : ℝ) : HasDerivAt e.symm (speed ε (e.symm x)) x := by
    have hp : 0 < speed ε (e.symm x) := by linarith [(speed_info hε (e.symm x)).1]
    simpa only [inv_inv] using (HasDerivAt.of_local_left_inverse (g := e.symm)
      (f := clock ε) e.symm.continuous.continuousAt (clock_deriv hε (e.symm x))
      (inv_ne_zero hp.ne') (Filter.Eventually.of_forall e.apply_symm_apply))
  let u (x : ℝ) := sin (e.symm x)
  let v (x : ℝ) := cos (e.symm x) * speed ε (e.symm x)
  have hu (x : ℝ) : HasDerivAt u (v x) x := (hasDerivAt_sin _).comp x (hP x)
  have huv : deriv u = v := funext fun x => (hu x).deriv
  refine ⟨hz ▸ e.strictMono (show 0 < 2*π by positivity),u, by simp [u,hi], ?_,
    fun x => abs_le.mpr ⟨neg_one_le_sin _, sin_le_one _⟩, ⟨e (π/2), by simp [u]⟩, ?_, ?_, ?_⟩
  · rw [huv]; simp only [v, hi, cos_zero, one_mul]
    linarith [(speed_info hε 0).1]
  · intro x
    have hs : e.symm (x+period ε) = e.symm x + 2*π := by
      apply e.injective
      rw [e.apply_symm_apply]
      change x + period ε = clock ε (e.symm x + 2*π)
      rw [clock_period hε]
      exact congrArg (· + period ε) (e.apply_symm_apply x).symm
    simp [u,hs]
  · intro p hpos hper
    by_contra! hsmall
    have zpos : 0 < e.symm p := e.lt_symm_apply.mpr (by rw [hz]; exact hpos)
    have zlt : e.symm p < 2*π := e.symm_apply_lt.mpr hsmall
    have hzero : sin (e.symm p) = 0 := by simpa [u,hi] using hper 0
    have hmid : e.symm p = π := by
      rcases lt_trichotomy (e.symm p) π with hl | he | hr
      · exact False.elim ((sin_pos_of_pos_of_lt_pi zpos hl).ne' hzero)
      · exact he
      · have hneg := sin_pos_of_pos_of_lt_pi (show 0 < e.symm p-π by linarith)
            (show e.symm p-π < π by linarith)
        have hperiod := sin_add_pi (e.symm p-π)
        rw [sub_add_cancel,hzero] at hperiod
        linarith
    have hdu : HasDerivAt (fun x : ℝ => u (x+p)) (v p) 0 := by
      simpa only [Function.comp_def,id_eq,zero_add,mul_one] using
        ((hu (0+p)).comp 0 ((hasDerivAt_id (0:ℝ)).add_const p))
    rw [show (fun x : ℝ => u (x+p)) = u from funext hper] at hdu
    have he := hdu.unique (hu 0)
    simp only [v,hi,hmid,cos_pi,cos_zero,neg_one_mul,one_mul] at he
    linarith [(speed_info hε π).1, (speed_info hε 0).1]
  · intro x
    refine ⟨(hu x).differentiableAt.hasDerivAt,?_⟩
    rw [huv]
    let t := e.symm x
    have h₁ := (hasDerivAt_cos t).comp x (hP x)
    have h₂ := (speed_derivative hε t).comp x (hP x)
    convert h₁.mul h₂ using 1
    · rfl
    change -sin t - ε * sin t ^ 3 =
      (-sin t * speed ε t) * speed ε t + cos t * (ε * sin t * cos t / (2 * speed ε t) * speed ε t)
    have hp : speed ε t ≠ 0 := by linarith [(speed_info hε t).1]
    rw [show ε * sin t * cos t / (2 * speed ε t) * speed ε t = ε * sin t * cos t / 2 by field_simp]
    have hsq := (speed_info hε t).2.2
    unfold weight at hsq
    linear_combination sin t * hsq - (ε * sin t / 2) * (sin_sq_add_cos_sq t)

private theorem reciprocal_error {ε : ℝ} (hε : |ε| ≤ 1/2) (t : ℝ) :
    |(speed ε t)⁻¹ - 1 + ε * weight t / 2| ≤ 3 * ε^2 := by
  let v := speed ε t
  obtain ⟨hl,_,hv⟩ := speed_info hε t
  change 1/2 ≤ v at hl
  change v ^ 2 = 1 + ε * weight t at hv
  have hpos : 0 < v := by linarith
  have herr : (v-1)*(v+1) = ε * weight t := by nlinarith only [hv]
  have hd : |v-1| ≤ |ε| := by
    calc |v-1| ≤ |v-1| * (v+1) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
         _ = |(v-1)*(v+1)| := by rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ v+1)]
         _ ≤ |ε| := by rw [herr,abs_mul,abs_of_nonneg (weight_range t).1]
                       exact mul_le_of_le_one_right (abs_nonneg _) (weight_range t).2
  have hf : v⁻¹ - 1 + ε * weight t / 2 = (v-1)^2 * ((v+2)/(2*v)) := by
    rw [← herr]
    field_simp
    ring
  change |v⁻¹ - 1 + ε * weight t / 2| ≤ _
  rw [hf,abs_of_nonneg (by positivity)]
  have hratio : (v+2)/(2*v) ≤ 3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  calc (v-1)^2 * ((v+2)/(2*v)) ≤ (v-1)^2 * 3 :=
         mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
       _ ≤ 3 * ε^2 := by
         have hh := (sq_le_sq).mpr hd
         linarith

private theorem period_integral_error {ε : ℝ} (hε : |ε| ≤ 1/2) :
    period ε - 2*π*(1-3*ε/8) =
      ∫ t in (0:ℝ)..2*π, ((speed ε t)⁻¹ - 1 + ε * weight t / 2) := by
  have hw : Continuous weight := by unfold weight; fun_prop
  have h₁ : IntervalIntegrable (fun t => (speed ε t)⁻¹ - 1) volume 0 (2*π) :=
    ((continuous_integrand hε).sub continuous_const).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t => ε * weight t / 2) volume 0 (2*π) :=
    ((continuous_const.mul hw).div_const 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_sub
    ((continuous_integrand hε).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
  have hsum : (∫ t in (0:ℝ)..2*π, 1 + sin t ^ 2) = 3*π := by
    rw [intervalIntegral.integral_add (f := fun _ : ℝ => (1:ℝ)) (g := fun t : ℝ => sin t^2)
      intervalIntegrable_const ((Real.continuous_sin.pow 2).intervalIntegrable _ _),integral_sin_sq]
    simp
    ring
  simp only [weight,intervalIntegral.integral_div,hsum,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul]
  change (∫ t in (0:ℝ)..2*π, (speed ε t)⁻¹) - _ = _
  ring

/-- Uniform quantitative expansion of the exact period on the two-sided interval
|ε| ≤ 1/2. The linear coefficient is −3π/4. -/
theorem period_expansion {ε : ℝ} (hε : |ε| ≤ 1/2) :
    |period ε - 2*π*(1-3*ε/8)| ≤ 6*π*ε^2 := by
  rw [period_integral_error hε]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2*π)
    (fun t _ => show ‖(speed ε t)⁻¹ - 1 + ε * weight t / 2‖ ≤ 3*ε^2 from reciprocal_error hε t)
  rw [Real.norm_eq_abs,sub_zero,abs_of_pos (show 0 < 2*π by positivity)] at h
  exact h.trans_eq (by ring)

/-- The first Poincaré–Lindstedt angular frequency is 1+(3/8)ε with a
uniform quadratic error bound, for the actual periodic Duffing orbit. -/
theorem frequency_expansion {ε : ℝ} (hε : |ε| ≤ 1/2) :
    |frequency ε - (1+3*ε/8)| ≤ 14*ε^2 := by
  let T := period ε / (2*π)
  let s := 3*ε/8
  have hT : 1/2 ≤ T := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*π)).mpr
    simpa only [sub_zero,clock_zero,period] using clock_growth hε (show 0 ≤ 2*π by positivity)
  have htp : 0 < T := by linarith
  have hp : period ε = 2*π*T := by dsimp [T]; field_simp
  have herr := period_expansion hε
  rw [hp,← mul_sub,abs_mul,abs_of_pos (show 0 < 2*π by positivity)] at herr
  have hres : |T-(1-s)| ≤ 3*ε^2 := by
    change |T-(1-3*ε/8)| ≤ _
    apply le_of_mul_le_mul_left _ (show 0 < 2*π by positivity)
    linarith
  have hs : |s| ≤ |ε| := by dsimp [s]; rw [abs_div,abs_mul]; norm_num; linarith [abs_nonneg ε]
  have ht : |1+s| ≤ 2 := by
    calc |1+s| ≤ |(1:ℝ)|+|s| := abs_add_le _ _
         _ ≤ 2 := by rw [abs_one]; linarith
  have iden : frequency ε - (1+s) = (s^2 - (1+s)*(T-(1-s)))/T := by
    unfold frequency
    rw [hp]
    field_simp
    ring
  change |frequency ε - (1+s)| ≤ _
  rw [iden,abs_div,abs_of_pos htp]
  apply (div_le_iff₀ htp).mpr
  calc |s^2 - (1+s)*(T-(1-s))| ≤ |s^2| + |(1+s)*(T-(1-s))| := abs_sub _ _
       _ ≤ ε^2 + 2*(3*ε^2) := by
         rw [abs_of_nonneg (sq_nonneg s),abs_mul]
         exact add_le_add (sq_le_sq.mpr hs) (mul_le_mul ht hres (abs_nonneg _) (by norm_num))
       _ ≤ 14 * ε^2 * T := by nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hT)]

/-- For amplitude A, the true frequency has correction 3εA²/8. The period
is minimal and the error is at most 14ε²A⁴ throughout |εA²| ≤ 1/2. -/
theorem amplitude_expansion {A ε : ℝ} (hA : 0 < A) (hsmall : |ε*A^2| ≤ 1/2) :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧ 0 < deriv u 0 ∧ (∀ x, |u x| ≤ A) ∧ (∃ x, u x = A) ∧
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic u p} (period (ε*A^2)) ∧
      (∀ x, HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (-u x - ε*u x^3) x) ∧
      |frequency (ε*A^2) - (1+3*ε*A^2/8)| ≤ 14*ε^2*A^4 := by
  obtain ⟨hp,w,hw₀,hv₀,hamp,⟨peak,hpeak⟩,hper,hmin,hw⟩ := periodic_solution hsmall
  let u (x : ℝ) := A*w x
  have hu (x : ℝ) : HasDerivAt u (A*deriv w x) x := (hw x).1.const_mul A
  have hd : deriv u = fun x => A * deriv w x := funext fun x => (hu x).deriv
  refine ⟨u, by simp [u,hw₀], hd ▸ mul_pos hA hv₀, ?_, ⟨peak, by simp [u,hpeak]⟩, ?_, ?_, ?_⟩
  · intro x
    change |A * w x| ≤ A
    rw [abs_mul, abs_of_pos hA]
    exact mul_le_of_le_one_right hA.le (hamp x)
  · exact ⟨⟨hp,fun x => congrArg (A * ·) (hper x)⟩,
      fun p h => hmin p h.1 (fun x => mul_left_cancel₀ hA.ne' (h.2 x))⟩
  · intro x
    refine ⟨(hu x).differentiableAt.hasDerivAt,?_⟩
    rw [hd]
    convert (hw x).2.const_mul A using 1
    dsimp [u]
    ring
  · convert frequency_expansion hsmall using 1 <;> ring_nf

end PDELib.Examples.DuffingFrequency
