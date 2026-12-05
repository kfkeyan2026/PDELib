import PDELibNextR8.Bubble.TranslationHalfLineUniqueness
import PDELibNextR8.Bubble.DipoleSmoothSource
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Identification of a smooth non-inner-zero forcing with the improper inverse

Original private PDELib proofs, 2026. The explicit physical disk family is
identified with the actual half-line Green construction, using derived endpoint
Wronskian limits and an integrability proof, not an assumed representation.
-/
noncomputable section
open MeasureTheory Real Filter Topology Set
namespace PDELibNextR8.TranslationSmoothBridge
open PDELibBubble.Jacobi (p z)
open PDELibNextR7.TranslationGreen
open PDELibNextR8.TranslationHalfLine

def profile (a t : ℝ) := (1+a)*w t-2*a*Real.exp t
def profileDeriv (a t : ℝ) := (1+a)*dw t-2*a*Real.exp t
def source (a t : ℝ) := -4*a*p t*Real.exp t

theorem profile_deriv (a t : ℝ) : HasDerivAt (profile a) (profileDeriv a t) t :=
  ((w_deriv t).const_mul (1+a)).sub ((Real.hasDerivAt_exp t).const_mul (2*a))

theorem profile_second (a t : ℝ) :
    HasDerivAt (profileDeriv a) ((1-2*p t)*profile a t+source a t) t := by
  convert ((dw_deriv t).const_mul (1+a)).sub ((Real.hasDerivAt_exp t).const_mul (2*a)) using 1
  · rfl
  · unfold profile source
    ring

theorem source_continuous (a : ℝ) : Continuous (source a) := by
  have Cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (PDELibBubble.Jacobi.dp t).continuousAt
  unfold source
  fun_prop

private theorem p_formula (t : ℝ) : p t=4*Real.exp (2*t)/(Real.exp (2*t)+1)^2 := by
  unfold p z
  field_simp
  ring

private theorem source_exp_bound (a t : ℝ) : |source a t|≤16*|a| *Real.exp (3*t) := by
  have E := Real.exp_pos (2*t)
  have P : 0<p t := by rw [p_formula];positivity
  have Q : p t≤4*Real.exp (2*t) := by
    rw [p_formula]
    apply (div_le_iff₀ (by positivity)).2
    have B : 1≤(Real.exp (2*t)+1)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left B (by positivity : 0≤4*Real.exp (2*t))]
  unfold source
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos P,abs_of_pos (Real.exp_pos _)]
  norm_num
  have X : Real.exp (3*t)=Real.exp (2*t)*Real.exp t := by rw [←Real.exp_add];congr 1;ring
  rw [X]
  have B := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right Q (Real.exp_pos t).le) (by positivity : 0≤4*|a|)
  nlinarith

/-- An elementary global exponential envelope is admissible on any inner half-line. -/
theorem exponential_admissible {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ} (_hM : 0≤M)
    (H : ∀ t, |g t|≤M*Real.exp (3*t)) (T : ℝ) :
    IntegrableOn (sourceWeight g) (Iic T) := by
  have I := ((integrableOn_exp_mul_Iic (a:=2) (by norm_num) T).add
    (integrableOn_exp_mul_Iic (a:=4) (by norm_num) T)).const_mul (2*M)
  apply I.mono' (show Continuous (sourceWeight g) by unfold sourceWeight weight;fun_prop).aestronglyMeasurable
  refine ae_of_all _ fun t => ?_
  have E : Real.exp |t|≤Real.exp t+Real.exp (-t) := by
    by_cases ht : 0≤t
    · rw [abs_of_nonneg ht];linarith [Real.exp_pos (-t)]
    · rw [abs_of_nonpos (le_of_not_ge ht)];linarith [Real.exp_pos t]
  have W : weight t≤2*(Real.exp t+Real.exp (-t)) := by
    unfold weight
    have A := Real.add_one_le_exp |t|
    linarith
  have G := mul_le_mul W (H t) (abs_nonneg (g t)) (by positivity : 0≤2*(Real.exp t+Real.exp (-t)))
  simp only [sourceWeight,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤weight t by unfold weight;positivity),abs_abs]
  calc
    _ ≤ (2*(Real.exp t+Real.exp (-t)))*(M*Real.exp (3*t)) := G
    _ = 2*M*(Real.exp (2*t)+Real.exp (4*t)) := by
      have A : Real.exp t*Real.exp (3*t)=Real.exp (4*t) := by rw [←Real.exp_add];congr 1;ring
      have B : Real.exp (-t)*Real.exp (3*t)=Real.exp (2*t) := by rw [←Real.exp_add];congr 1;ring
      linear_combination 2*M*A+2*M*B

theorem source_admissible (a T : ℝ) : IntegrableOn (sourceWeight (source a)) (Iic T) :=
  exponential_admissible (source_continuous a) (by positivity) (source_exp_bound a) T

private theorem z_limit : Tendsto z atBot (𝓝 (-1)) := by
  have E : Tendsto (fun t : ℝ => Real.exp (2*t)) atBot (𝓝 0) := by
    convert Real.tendsto_exp_atBot.pow 2 using 1
    · ext t
      rw [show 2*t=t+t by ring,Real.exp_add,pow_two]
    · norm_num
  convert (E.sub_const 1).div (E.add_const 1) (by norm_num) using 1 <;> first | rfl | norm_num

private theorem time_exp_limit : Tendsto (fun t : ℝ => t*Real.exp t) atBot (𝓝 0) := by
  have H := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_neg_atBot_atTop
  simpa using H.neg

private theorem h_exp_identity (t : ℝ) :
    Real.exp t*(h t-dh t)= -1/2-Real.exp t*w t/2+(t*Real.exp t)*w t*(1+z t)/2 := by
  have E := (Real.exp_pos t).ne'
  unfold h dh s c
  rw [Real.exp_neg]
  field_simp
  ring

private theorem h_exp_limit :
    Tendsto (fun t : ℝ => Real.exp t*(h t-dh t)) atBot (𝓝 (-1/2)) := by
  have E := Real.tendsto_exp_atBot.mul w_tendsto_zero
  have F := ((time_exp_limit.mul w_tendsto_zero).mul (z_limit.const_add 1)).div_const 2
  have H := ((tendsto_const_nhds (x:=(-1/2:ℝ))).sub (E.div_const 2)).add F
  simpa only [mul_zero,zero_mul,zero_div,sub_zero,add_zero,h_exp_identity] using H

theorem wMoment_limit (a : ℝ) :
    Tendsto (wMoment (profile a) (profileDeriv a)) atBot (𝓝 0) := by
  have H := (Real.tendsto_exp_atBot.mul
    (w_tendsto_zero.mul (z_limit.const_add 1))).const_mul (-2*a)
  have E : wMoment (profile a) (profileDeriv a)=
      fun t => (-2*a)*(Real.exp t*(w t*(1+z t))) := by
    funext t
    unfold wMoment profile profileDeriv dw
    ring
  rw [E]
  simpa using H

theorem hMoment_limit (a : ℝ) :
    Tendsto (hMoment (profile a) (profileDeriv a)) atBot (𝓝 (-1)) := by
  have H := (tendsto_const_nhds (x:=-(1+a))).sub (h_exp_limit.const_mul (2*a))
  have E : hMoment (profile a) (profileDeriv a)=
      fun t => -(1+a)-2*a*(Real.exp t*(h t-dh t)) := by
    funext t
    unfold hMoment profile profileDeriv
    linear_combination -(1+a)*wronskian t
  rw [E]
  convert H using 1
  ring

theorem profile_outer_zero {a : ℝ} (ha : 0<a) :
    profile a (PDELibBubble.Physical.outer a)=0 := by
  have E := PDELibBubble.Physical.dilation ha (by norm_num : (0:ℝ)<1)
  change z (PDELibBubble.Physical.outer a)=(1-a)/(1+a) at E
  unfold profile w
  rw [E]
  have A : 1+a≠0 := by positivity
  field_simp
  ring

/-- The smooth forcing is genuinely inverted by the constructed improper Green
operator, with all integrability and endpoint hypotheses discharged. -/
theorem inverse_eq_profile {a t : ℝ} (ha : 0<a) (ht : t≤PDELibBubble.Physical.outer a) :
    PDELibNextR8.TranslationHalfLine.inverse (PDELibBubble.Physical.outer a) (source a) t=
      profile a t := by
  exact inverse_eq_of_wronskian_limits ht (source_continuous a) (source_admissible a _)
    (fun s _ => profile_deriv a s) (fun s _ => profile_second a s)
    (wMoment_limit a) (hMoment_limit a) (profile_outer_zero ha)

/-- Physical translation field of the actual half-line inverse, extended at the
origin by its proved zero limit; the next theorem identifies its smooth extension. -/
def greenField (a x y : ℝ) :=
  if PDELibBubble.Disk.radiusSq x y=0 then 0 else
    PDELibNextR7.Dipole.field a
      (PDELibNextR8.TranslationHalfLine.inverse (PDELibBubble.Physical.outer a) (source a)) x y /
        Real.sqrt a

theorem physical_profile {a x y : ℝ} (ha : 0<a) (hs : 0<PDELibBubble.Disk.radiusSq x y) :
    PDELibNextR7.Dipole.field a (profile a) x y /Real.sqrt a=
      DipoleSmoothSource.solution a x y := by
  have Z := PDELibBubble.Physical.dilation ha hs
  have S := Real.sq_sqrt ha.le
  have E := (Real.exp_pos (PDELibBubble.Physical.logRadius a (PDELibBubble.Disk.radiusSq x y))).ne'
  have A : a+PDELibBubble.Disk.radiusSq x y≠0 := by positivity
  have B : PDELibBubble.Disk.radiusSq x y+a≠0 := by positivity
  have D := (Real.sqrt_pos.2 ha).ne'
  unfold PDELibNextR7.Dipole.field PDELibNextR7.Dipole.radial profile w
  rw [Z,Real.exp_neg]
  unfold DipoleSmoothSource.solution PDELibNextR6.Bubble.translationX
  field_simp
  rw [S]
  ring

/-- The actual improper inverse, including its centre extension, is the smooth
classical physical family on the complete closed disk. -/
theorem greenField_eq_solution {a x y : ℝ} (ha : 0<a)
    (hb : PDELibBubble.Disk.radiusSq x y≤1) :
    greenField a x y=DipoleSmoothSource.solution a x y := by
  by_cases H : PDELibBubble.Disk.radiusSq x y=0
  · have X : x=0 := by unfold PDELibBubble.Disk.radiusSq at H;nlinarith [sq_nonneg y,sq_nonneg x]
    unfold greenField
    rw [ite_eq_left_iff.mpr (fun h => (h H).elim)]
    simp [DipoleSmoothSource.solution,PDELibNextR6.Bubble.translationX,X]
  · have hs : 0<PDELibBubble.Disk.radiusSq x y :=
      lt_of_le_of_ne (by unfold PDELibBubble.Disk.radiusSq;positivity) (Ne.symm H)
    have ht : PDELibBubble.Physical.logRadius a (PDELibBubble.Disk.radiusSq x y)≤
        PDELibBubble.Physical.outer a := by
      unfold PDELibBubble.Physical.outer PDELibBubble.Physical.logRadius
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply Real.log_le_log (div_pos hs ha)
      exact div_le_div_of_nonneg_right hb ha.le
    unfold greenField
    rw [ite_eq_right H]
    change (x*(Real.exp (-PDELibBubble.Physical.logRadius a (PDELibBubble.Disk.radiusSq x y))*
      PDELibNextR8.TranslationHalfLine.inverse (PDELibBubble.Physical.outer a) (source a)
        (PDELibBubble.Physical.logRadius a (PDELibBubble.Disk.radiusSq x y))))/Real.sqrt a= _
    rw [inverse_eq_profile ha ht]
    exact physical_profile ha hs

/-- The log-radius source is exactly the earlier Cartesian forcing, including
its value at the centre. -/
theorem physical_source {a : ℝ} (ha : 0<a) (x y : ℝ) :
    PDELibNextR7.Dipole.forcing a (source a) x y=DipoleSmoothSource.forcing a x y := by
  by_cases H : PDELibBubble.Disk.radiusSq x y=0
  · have X : x=0 := by unfold PDELibBubble.Disk.radiusSq at H;nlinarith [sq_nonneg y,sq_nonneg x]
    unfold PDELibNextR7.Dipole.forcing
    rw [ite_eq_left_iff.mpr (fun h => (h H).elim)]
    simp [DipoleSmoothSource.forcing,X]
  · have hs : 0<PDELibBubble.Disk.radiusSq x y :=
      lt_of_le_of_ne (by unfold PDELibBubble.Disk.radiusSq;positivity) (Ne.symm H)
    have Z := PDELibBubble.Physical.dilation ha hs
    have S := Real.sq_sqrt ha.le
    have E := (Real.exp_pos (PDELibBubble.Physical.logRadius a (PDELibBubble.Disk.radiusSq x y))).ne'
    have A : a+PDELibBubble.Disk.radiusSq x y≠0 := by positivity
    have B : PDELibBubble.Disk.radiusSq x y+a≠0 := by positivity
    have D := (Real.sqrt_pos.2 ha).ne'
    unfold PDELibNextR7.Dipole.forcing
    rw [ite_eq_right H]
    unfold source p
    rw [Z,Real.exp_neg]
    unfold DipoleSmoothSource.forcing PDELibNextR6.Bubble.potential
    field_simp
    rw [S]
    ring

end PDELibNextR8.TranslationSmoothBridge
