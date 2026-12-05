import PDELibNextR7.Bubble.TranslationGreen
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Translation-channel inverse with an actual improper inner endpoint

Original Lean proofs for private PDELib research, 2026. Reuses the recorded R7
translation fundamental solutions and the R5 half-line variation-of-parameters
argument. The source is continuous with a finite explicit exponential absolute
moment; it need not vanish on any inner interval. The statements concern a
single log-radius channel, not yet its Cartesian centre extension or a complete
general-domain complement inverse.
-/
noncomputable section
open MeasureTheory Real Filter Topology Set
namespace PDELibNextR8.TranslationHalfLine
open PDELibBubble.Jacobi (prim p)
open PDELibNextR7.TranslationGreen

def total (T : ℝ) (v : ℝ → ℝ) := ∫ s in Iic T, v s
def sourceWeight (g : ℝ → ℝ) (s : ℝ) := weight s * |g s|
def center (T : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  green T g t + h t * total T (w*g) - w t * total T (h*g)
def inverse (T : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  center T g t - (center T g T / w T) * w t

theorem moment_integrable {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    IntegrableOn (w*g) (Iic T) ∧ IntegrableOn (h*g) (Iic T) := by
  constructor
  · apply hi.mono' (cw.mul hg).aestronglyMeasurable
    refine ae_of_all _ fun s => ?_
    simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,sourceWeight]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (abs_w s).trans
    unfold weight
    have E := Real.add_one_le_exp |s|
    linarith [abs_nonneg s]
  · apply hi.mono' (ch.mul hg).aestronglyMeasurable
    exact ae_of_all _ fun s => by
      simpa [sourceWeight,Real.norm_eq_abs,abs_mul] using
        mul_le_mul_of_nonneg_right (abs_h s) (abs_nonneg (g s))

theorem from_left {T : ℝ} {v : ℝ → ℝ} (hv : IntegrableOn v (Iic T)) :
    Tendsto (fun l => prim l v T) atBot (𝓝 (total T v)) :=
  intervalIntegral_tendsto_integral_Iic T hv tendsto_id

theorem split {t T : ℝ} (ht : t≤T) {v : ℝ → ℝ} (hc : Continuous v)
    (hv : IntegrableOn v (Iic T)) :
    total t v = total T v + prim T v t := by
  have hl := from_left (hv.mono_set (Iic_subset_Iic.mpr ht))
  have hu := (from_left hv).add (tendsto_const_nhds (x := prim T v t))
  apply tendsto_nhds_unique hl
  apply hu.congr'
  exact Eventually.of_forall fun l => intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable l T) (hc.intervalIntegrable T t)

/-- The construction really uses the convergent integrals from minus infinity. -/
theorem center_eq_improper {T t : ℝ} (ht : t≤T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    center T g t = h t * total t (w*g) - w t * total t (h*g) := by
  obtain ⟨iw,ih⟩ := moment_integrable hg hi
  rw [split ht (cw.mul hg) iw,split ht (ch.mul hg) ih]
  unfold center green
  ring

theorem center_deriv (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (center T g)
      (slope T g t + dh t * total T (w*g) - dw t * total T (h*g)) t :=
  ((green_deriv T t hg).add ((h_deriv t).mul_const _)).sub ((w_deriv t).mul_const _)

theorem inverse_deriv (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (inverse T g)
      (slope T g t + dh t * total T (w*g) - dw t * total T (h*g)
        - (center T g T / w T) * dw t) t :=
  (center_deriv T t hg).sub ((w_deriv t).const_mul _)

theorem inverse_second_deriv (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (fun s => slope T g s + dh s * total T (w*g)
      - dw s * total T (h*g) - (center T g T / w T) * dw s)
      ((1-2*p t)*inverse T g t+g t) t := by
  convert ((((slope_deriv T t hg).add ((dh_deriv t).mul_const _)).sub
    ((dw_deriv t).mul_const _)).sub ((dw_deriv t).const_mul (center T g T / w T))) using 1
  unfold inverse center
  ring

/-- Actual ODE equation, with no hypothesis that the inner source is zero. -/
theorem right_inverse (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    deriv (deriv (inverse T g)) t + (2*p t-1)*inverse T g t = g t := by
  rw [show deriv (inverse T g)=_ from funext fun s => (inverse_deriv T s hg).deriv,
    (inverse_second_deriv T t hg).deriv]
  ring

theorem trace (T : ℝ) (g : ℝ → ℝ) : inverse T g T=0 := by
  unfold inverse
  field_simp [(w_pos T).ne']
  ring

/-- The source moment removes the small boundary denominator exactly. -/
theorem inverse_of_moment (T t : ℝ) {g : ℝ → ℝ}
    (hm : total T (w*g)=0) :
    inverse T g t = center T g t + w t * total T (h*g) := by
  have E : center T g T = -w T * total T (h*g) := by simp [center,green,prim,hm]
  unfold inverse
  rw [E]
  field_simp [(w_pos T).ne']
  ring

private theorem interval_control {L T l u : ℝ} (hl : L≤l) (hlu : l≤u) (hu : u≤T)
    {g v : ℝ → ℝ} (hg : Continuous g) (hv : Continuous v) (b : ℝ)
    (H : ∀ s ∈ Icc l u, |b*v s|≤sourceWeight g s) :
    |b*prim l v u|≤PDELibNextR7.TranslationGreen.size L T g := by
  have hw : Continuous (sourceWeight g) := by unfold sourceWeight weight;fun_prop
  unfold prim PDELibNextR7.TranslationGreen.size
  rw [←intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hlu).trans ?_
  refine (intervalIntegral.integral_mono_on hlu ((continuous_const.mul hv).abs.intervalIntegrable _ _)
    (hw.intervalIntegrable _ _) H).trans ?_
  apply intervalIntegral.integral_mono_interval hl hlu hu _ (hw.intervalIntegrable _ _)
  exact Filter.Eventually.of_forall fun s => by unfold sourceWeight weight;positivity

/-- Actual improper Green solution bound; its constant does not depend on the
outer endpoint. The stated moment is a source condition, not solution orthogonality. -/
theorem center_bound {T t : ℝ} (ht : t≤T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (sourceWeight g) (Iic T))
    (hm : total T (w*g)=0) : |center T g t|≤2*total T (sourceWeight g) := by
  obtain ⟨iw,ih⟩ := moment_integrable hg hi
  have ctl (v : ℝ → ℝ) (hv : Continuous v) (iv : IntegrableOn v (Iic T)) (b : ℝ)
      (H : ∀ s≤t, |b*v s|≤sourceWeight g s) :
      |b*total t v|≤total T (sourceWeight g) := by
    apply le_of_tendsto_of_tendsto
      ((tendsto_const_nhds.mul (from_left (iv.mono_set (Iic_subset_Iic.mpr ht)))).abs)
      (from_left hi)
    filter_upwards [eventually_le_atBot t] with l hl
    exact interval_control le_rfl hl ht hg hv b fun s hs => H s hs.2
  have growth (s : ℝ) (hs : |t|≤|s|) : |h t*(w*g) s|≤sourceWeight g s := by
    simp only [Pi.mul_apply,abs_mul,sourceWeight,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) (abs_w s)).trans
        ((abs_h t).trans (weight_mono hs))) (abs_nonneg _)
  have A : |h t*total t (w*g)|≤total T (sourceWeight g) := by
    by_cases hn : t≤0
    · exact ctl _ (cw.mul hg) iw _ fun s hs =>
        growth s (by rw [abs_of_nonpos hn,abs_of_nonpos (hs.trans hn)];linarith)
    · rw [split ht (cw.mul hg) iw,hm,zero_add]
      unfold prim
      rw [intervalIntegral.integral_symm t T,mul_neg,abs_neg]
      apply le_of_tendsto_of_tendsto tendsto_const_nhds (from_left hi)
      filter_upwards [eventually_le_atBot t] with l hl
      apply interval_control hl ht le_rfl hg (cw.mul hg)
      exact fun s hs => growth s (by
        rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith [hs.1])]
        exact hs.1)
  have B : |w t*total t (h*g)|≤total T (sourceWeight g) := by
    apply ctl _ (ch.mul hg) ih
    intro s _
    simp only [Pi.mul_apply,abs_mul,sourceWeight,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) (abs_w t)).trans (abs_h s)) (abs_nonneg _)
  rw [center_eq_improper ht hg hi]
  exact (abs_sub _ _).trans (by linarith)

theorem h_moment_bound {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    |total T (h*g)|≤total T (sourceWeight g) := by
  have ih := (moment_integrable hg hi).2
  apply le_of_tendsto_of_tendsto (from_left ih).abs (from_left hi)
  filter_upwards [eventually_le_atBot T] with l hl
  exact PDELibNextR7.TranslationGreen.h_moment_bound hl hg

/-- Endpoint-independent half-line bound for continuous, moment-free sources of
finite exponential absolute moment, with no inner vanishing hypothesis. -/
theorem uniform_bound {T t : ℝ} (ht : t≤T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (sourceWeight g) (Iic T))
    (hm : total T (w*g)=0) : |inverse T g t|≤3*total T (sourceWeight g) := by
  rw [inverse_of_moment T t hm]
  have A := center_bound ht hg hi hm
  have B := h_moment_bound hg hi
  have C : |w t * total T (h*g)|≤total T (sourceWeight g) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_w t)).trans B
  exact (abs_add_le _ _).trans (by linarith)

/-- The improper construction suppresses the growing inner homogeneous mode.
The estimate uses the shrinking tail, without a zero total source moment. -/
theorem center_inner_tail {T t : ℝ} (ht : t≤T) (hn : t≤0) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    |center T g t|≤2*total t (sourceWeight g) := by
  obtain ⟨iw,ih⟩ := moment_integrable hg hi
  have jt := Iic_subset_Iic.mpr ht
  have ctl (v : ℝ → ℝ) (hv : Continuous v) (iv : IntegrableOn v (Iic T)) (b : ℝ)
      (H : ∀ s≤t, |b*v s|≤sourceWeight g s) :
      |b*total t v|≤total t (sourceWeight g) := by
    apply le_of_tendsto_of_tendsto
      ((tendsto_const_nhds.mul (from_left (iv.mono_set jt))).abs)
      (from_left (hi.mono_set jt))
    filter_upwards [eventually_le_atBot t] with l hl
    exact interval_control le_rfl hl le_rfl hg hv b fun s hs => H s hs.2
  have A : |h t*total t (w*g)|≤total t (sourceWeight g) := by
    apply ctl _ (cw.mul hg) iw
    intro s hs
    have H : |t|≤|s| := by rw [abs_of_nonpos hn,abs_of_nonpos (hs.trans hn)];linarith
    simp only [Pi.mul_apply,abs_mul,sourceWeight,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) (abs_w s)).trans
        ((abs_h t).trans (weight_mono H))) (abs_nonneg _)
  have B : |w t*total t (h*g)|≤total t (sourceWeight g) := by
    apply ctl _ (ch.mul hg) ih
    intro s _
    simp only [Pi.mul_apply,abs_mul,sourceWeight,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) (abs_w t)).trans (abs_h s)) (abs_nonneg _)
  rw [center_eq_improper ht hg hi]
  exact (abs_sub _ _).trans (by linarith)

theorem center_tendsto_zero {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    Tendsto (center T g) atBot (𝓝 0) := by
  have H : Tendsto (fun t => 2*total t (sourceWeight g)) atBot (𝓝 0) := by
    simpa [total] using (tendsto_integral_Iic_zero (f := sourceWeight g) (μ := volume) tendsto_id).const_mul 2
  apply squeeze_zero_norm' _ H
  filter_upwards [eventually_le_atBot T,eventually_le_atBot 0] with t ht hn
  simpa [Real.norm_eq_abs] using center_inner_tail ht hn hg hi

theorem w_tendsto_zero : Tendsto w atBot (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun t => (w_pos t).le) _
    (by simpa using Real.tendsto_exp_atBot.const_mul 2)
  refine Eventually.of_forall fun t => ?_
  have Z := neg_le_abs (PDELibBubble.Jacobi.z t)
  have A := PDELibBubble.Jacobi.abs_z t
  unfold w
  nlinarith [Real.exp_pos t]

/-- The actual zero-trace inverse approaches zero at the inner endpoint for all
admissible sources, including sources nonzero on every inner interval. -/
theorem inverse_tendsto_zero {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    Tendsto (inverse T g) atBot (𝓝 0) := by
  change Tendsto (fun t => center T g t - (center T g T / w T) * w t) atBot (𝓝 0)
  simpa only [mul_zero, sub_zero] using (center_tendsto_zero hg hi).sub
    (w_tendsto_zero.const_mul (center T g T / w T))

end PDELibNextR8.TranslationHalfLine
