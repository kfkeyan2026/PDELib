import PDELibNextR12.Bubble.ScaleSource

/-!
# The actual finite inner trace of the radial scale inverse

Original private PDELib R12 proofs, 2026. The radial homogeneous mode tends
to -1, unlike the translation mode. The constructed zero outer-trace inverse
therefore has a genuine, generally nonzero finite inner value. No fictitious
zero inner condition is imposed. Source-moment correction remains distinct
from solution-space orthogonality and from Cartesian C² regularity.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR12.ScaleInner
open PDELibBubble.Jacobi
open PDELibBubble.HalfLine (weight total center zeroTrace)
open ScaleSource (from_left)

theorem h_moment_integrable {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (weight g) (Iic T)) : IntegrableOn (h*g) (Iic T) := by
  apply hi.mono' (ch.mul hg).aestronglyMeasurable
  exact ae_of_all _ fun s => by
    simpa [weight,Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_right (abs_h s) (abs_nonneg (g s))

theorem split {t T : ℝ} (ht : t≤T) {v : ℝ → ℝ} (hc : Continuous v)
    (hv : IntegrableOn v (Iic T)) : total t v=total T v+prim T v t :=
  PDELibNextR8.TranslationHalfLine.split ht hc hv

theorem center_eq_improper {T t : ℝ} (ht : t≤T) {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (weight g) (Iic T)) :
    center T g t=h t*total t (z*g)-z t*total t (h*g) := by
  rw [split ht (cz.mul hg) (ScaleSource.moment_integrable hg hi),
    split ht (ch.mul hg) (h_moment_integrable hg hi)]
  unfold PDELibBubble.HalfLine.center green
  ring

/-- Shrinking-tail estimate suppresses the logarithmically growing inner mode. -/
theorem center_inner_tail {T t : ℝ} (ht : t≤T) (hn : t≤0) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T)) :
    |center T g t|≤2*total t (weight g) := by
  have jt := Iic_subset_Iic.mpr ht
  have ctl (v : ℝ → ℝ) (hv : Continuous v) (iv : IntegrableOn v (Iic T)) (b : ℝ)
      (H : ∀s≤t, |b*v s|≤weight g s) : |b*total t v|≤total t (weight g) := by
    apply le_of_tendsto_of_tendsto
      ((tendsto_const_nhds.mul (from_left (iv.mono_set jt))).abs)
      (from_left (hi.mono_set jt))
    filter_upwards [eventually_le_atBot t] with l hl
    exact PDELibBubble.Jacobi.control le_rfl hl le_rfl hg hv b (fun s hs => H s hs.2)
  have A : |h t*total t (z*g)|≤total t (weight g) := by
    apply ctl _ (cz.mul hg) (ScaleSource.moment_integrable hg hi)
    intro s hs
    have H : |t|≤|s| := by rw [abs_of_nonpos hn,abs_of_nonpos (hs.trans hn)];linarith
    simp only [Pi.mul_apply,abs_mul,weight,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) (abs_z s)).trans ((abs_h t).trans (by linarith)))
      (abs_nonneg _)
  have B : |z t*total t (h*g)|≤total t (weight g) := by
    apply ctl _ (ch.mul hg) (h_moment_integrable hg hi)
    intro s _
    simp only [Pi.mul_apply,abs_mul,weight,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) (abs_z t)).trans (abs_h s)) (abs_nonneg _)
  rw [center_eq_improper ht hg hi]
  exact (abs_sub _ _).trans (by linarith)

theorem center_tendsto_zero {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (weight g) (Iic T)) : Tendsto (center T g) atBot (𝓝 0) := by
  have H : Tendsto (fun t => 2*total t (weight g)) atBot (𝓝 0) := by
    simpa [total] using (tendsto_integral_Iic_zero (f:=weight g) (μ:=volume) tendsto_id).const_mul 2
  apply squeeze_zero_norm' _ H
  filter_upwards [eventually_le_atBot T,eventually_le_atBot 0] with t ht hn
  simpa [Real.norm_eq_abs] using center_inner_tail ht hn hg hi

theorem z_tendsto_neg_one : Tendsto z atBot (𝓝 (-1)) := by
  have E : Tendsto (fun t : ℝ => Real.exp (2*t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos (by norm_num : (0:ℝ)<2)).mpr tendsto_id)
  change Tendsto (fun t => (Real.exp (2*t)-1)/(Real.exp (2*t)+1)) atBot (𝓝 (-1))
  convert (E.sub_const 1).div (E.add_const 1) (by norm_num : (0:ℝ)+1≠0) using 1; norm_num

/-- Actual radial finite inner value; it is not generally zero. -/
theorem zeroTrace_inner_limit {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (weight g) (Iic T)) :
    Tendsto (zeroTrace T g) atBot (𝓝 (center T g T/z T)) := by
  change Tendsto (fun t => center T g t-(center T g T/z T)*z t) atBot _
  simpa only [mul_neg_one,zero_sub,neg_neg] using
    (center_tendsto_zero hg hi).sub (z_tendsto_neg_one.const_mul (center T g T/z T))

def innerValue (T : ℝ) (g : ℝ → ℝ) := center T (ScaleSource.project T g) T/z T

theorem solution_inner_limit {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (weight g) (Iic T)) :
    Tendsto (ScaleSource.solution T g) atBot (𝓝 (innerValue T g)) :=
  zeroTrace_inner_limit (ScaleSource.project_continuous T hg) (ScaleSource.project_integrable hg hi)

theorem innerValue_eq_moment {T : ℝ} (hT : 1≤T) (hz : z T≠0) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T)) :
    innerValue T g= -total T (h*ScaleSource.project T g) := by
  simp only [innerValue,PDELibBubble.HalfLine.center,green,prim,intervalIntegral.integral_same,mul_zero,sub_self,zero_add]
  rw [ScaleSource.moment_zero hT hg hi]
  field_simp [hz]
  ring

end PDELibNextR12.ScaleInner
