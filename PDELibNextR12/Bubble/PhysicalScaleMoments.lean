import PDELibNextR12.Bubble.PhysicalScale
import PDELibNextR12.Bubble.ScaleSource

/-!
# Actual planar moments for the dilation mode

Original private PDELib R12 proofs, 2026. Polar area and logarithmic change of
variables identify the scale Gram and its mixed translation moments, using the
same inherited continuous annular cutoff. Density integrability is proved
separately; zero mixed moments are not totalized nonintegrable integrals.
All inherited authors and private research provenance remain applicable.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR12.PhysicalScaleMoments
open PDELibNextR12.PhysicalScale
open PDELibNextR12.ScaleSource (source source_zero gram gram_pos)
open PDELibNextR10.PhysicalOrthogonality (logRadius cutoffWeight)
open PDELibNextR10.PhysicalSupport (cutoffWeight_continuous cutoffWeight_inner cutoffWeight_outer)
open PDELibNextR11.PhysicalTranslations (dipole angular)

def pairing (v : ℝ → ℝ) : ℝ := PDELibBubble.Jacobi.prim (-1) (source*v) 1
def radialDensity (δ : ℝ) (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  source (logRadius δ r)*v (logRadius δ r)/r
def density (δ : ℝ) (v : ℝ → ℝ) (x : ℂ) : ℝ :=
  cutoffWeight δ x*mode δ x*v (logRadius δ ‖x‖)
def mixedDensity (δ : ℝ) (v : ℝ → ℝ) (a x : ℂ) : ℝ :=
  cutoffWeight δ x*mode δ x*dipole δ v a x

theorem radial_integral {δ : ℝ} (hδ : 0<δ) (v : ℝ → ℝ) :
    (∫r in Ioi (0:ℝ), radialDensity δ v r)=pairing v := by
  rw [←integral_comp_exp]
  have E (t : ℝ) : Real.exp t • radialDensity δ v (Real.exp t)=
      source (t-Real.log δ)*v (t-Real.log δ) := by
    simp only [radialDensity,logRadius,Real.log_div (Real.exp_ne_zero _) hδ.ne',Real.log_exp,smul_eq_mul]
    field_simp
  simp_rw [E]
  change (∫x, (fun y => source y*v y) (x-Real.log δ))=pairing v
  rw [integral_sub_right_eq_self (μ:=volume) (fun y => source y*v y) (Real.log δ)]
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro t ht
  by_contra H
  have Q : 1≤|t| := by
    simp only [mem_Ioc,not_and_or,not_lt,not_le] at H
    rcases H with H|H
    · exact (by linarith : 1≤-t).trans (neg_le_abs t)
    · exact (by linarith : 1≤t).trans (le_abs_self t)
  exact ht (by simp [source_zero Q])

theorem polar_density {δ : ℝ} (hδ : 0<δ) (v : ℝ → ℝ) {r θ : ℝ} (hr : 0<r) :
    r*density δ v (Complex.polarCoord.symm (r,θ))=radialDensity δ v r := by
  have hn : ‖Complex.polarCoord.symm (r,θ)‖=r := by
    rw [Complex.norm_polarCoord_symm,abs_of_pos hr]
  have hx : Complex.polarCoord.symm (r,θ)≠0 := by
    intro H;rw [H,norm_zero] at hn;linarith
  unfold density
  rw [mode_log hδ hx]
  simp only [cutoffWeight,hn,radialDensity,source]
  field_simp

theorem area_pairing {δ : ℝ} (hδ : 0<δ) (v : ℝ → ℝ) :
    (∫x : ℂ,density δ v x)=(2*Real.pi)*pairing v := by
  rw [←Complex.integral_comp_polarCoord_symm]
  calc
    _ = ∫p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        radialDensity δ v p.1*(1:ℝ) := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      simpa only [mul_one,smul_eq_mul] using polar_density hδ v hp.1
    _ = (∫r in Ioi (0:ℝ),radialDensity δ v r)*
        (∫θ in Ioo (-Real.pi) Real.pi,(1:ℝ)) := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact setIntegral_prod_mul (μ:=volume) (ν:=volume) (radialDensity δ v) (fun _ : ℝ => (1:ℝ)) _ _
    _ = _ := by
      rw [radial_integral hδ,←integral_Ioc_eq_integral_Ioo,
        ←intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one]
      ring

theorem density_continuous {δ : ℝ} (hδ : 0<δ) {v : ℝ → ℝ} (hv : Continuous v) :
    Continuous (density δ v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    apply (continuousAt_const : ContinuousAt (fun _ : ℂ => (0:ℝ)) 0).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (mul_pos hδ (Real.exp_pos (-1)))] with x hx
    have hn : ‖x‖≤δ*Real.exp (-1) := (by simpa only [mem_ball,dist_zero_right] using hx : ‖x‖<δ*Real.exp (-1)).le
    simp [density,cutoffWeight_inner hδ hn]
  · have hl : ContinuousAt (fun x : ℂ => logRadius δ ‖x‖) x :=
      (continuous_norm.continuousAt.div_const δ).log (div_ne_zero (norm_ne_zero_iff.mpr hx) hδ.ne')
    exact ((cutoffWeight_continuous hδ).continuousAt.mul (mode_continuous hδ).continuousAt).mul
      (hv.continuousAt.comp hl)

theorem density_compactSupport {δ : ℝ} (hδ : 0<δ) (v : ℝ → ℝ) : HasCompactSupport (density δ v) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℂ) (δ*Real.exp 1))
  intro x hx
  have hn : δ*Real.exp 1≤‖x‖ := (by simpa only [mem_closedBall,dist_zero_right,not_le] using hx : δ*Real.exp 1<‖x‖).le
  simp [density,cutoffWeight_outer hδ hn]

theorem density_integrable {δ : ℝ} (hδ : 0<δ) {v : ℝ → ℝ} (hv : Continuous v) :
    Integrable (density δ v) :=
  (density_continuous hδ hv).integrable_of_hasCompactSupport (density_compactSupport hδ v)

theorem scale_gram_positive {δ : ℝ} (hδ : 0<δ) :
    0 < ∫x : ℂ,density δ PDELibBubble.Jacobi.z x := by
  rw [area_pairing hδ]
  have E : pairing PDELibBubble.Jacobi.z=gram := by
    unfold pairing gram
    congr 1
    exact mul_comm _ _
  rw [E]
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) gram_pos

theorem angular_mean_zero (a : ℂ) :
    (∫θ in Ioo (-Real.pi) Real.pi,angular a θ)=0 := by
  rw [←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  unfold angular
  rw [intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul,integral_cos,integral_sin]
    simp
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem polar_mixed {δ : ℝ} (hδ : 0<δ) (v : ℝ → ℝ) (a : ℂ) {r θ : ℝ} (hr : 0<r) :
    r*mixedDensity δ v a (Complex.polarCoord.symm (r,θ))=radialDensity δ v r*angular a θ := by
  have hn : ‖Complex.polarCoord.symm (r,θ)‖=r := by
    rw [Complex.norm_polarCoord_symm,abs_of_pos hr]
  have hx : Complex.polarCoord.symm (r,θ)≠0 := by intro H;rw [H,norm_zero] at hn;linarith
  have hre : (Complex.polarCoord.symm (r,θ)).re=r*Real.cos θ := by
    rw [Complex.polarCoord_symm_apply]
    simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_mul]
  have him : (Complex.polarCoord.symm (r,θ)).im=r*Real.sin θ := by
    rw [Complex.polarCoord_symm_apply]
    simp only [Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,zero_mul,zero_add]
  unfold mixedDensity
  rw [mode_log hδ hx]
  simp only [cutoffWeight,dipole,hn,hre,him,radialDensity,source,angular]
  field_simp

theorem mixed_area_zero {δ : ℝ} (hδ : 0<δ) (v : ℝ → ℝ) (a : ℂ) :
    (∫x : ℂ,mixedDensity δ v a x)=0 := by
  rw [←Complex.integral_comp_polarCoord_symm]
  calc
    _ = ∫p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        radialDensity δ v p.1*angular a p.2 := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp;exact polar_mixed hδ v a hp.1
    _ = (∫r in Ioi (0:ℝ),radialDensity δ v r)*
        (∫θ in Ioo (-Real.pi) Real.pi,angular a θ) := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact setIntegral_prod_mul (μ:=volume) (ν:=volume) (radialDensity δ v) (angular a) _ _
    _ = 0 := by rw [angular_mean_zero,mul_zero]

theorem mixed_continuous {δ : ℝ} (hδ : 0<δ) {v : ℝ → ℝ} (hv : Continuous v) (a : ℂ) :
    Continuous (mixedDensity δ v a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    apply (continuousAt_const : ContinuousAt (fun _ : ℂ => (0:ℝ)) 0).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (mul_pos hδ (Real.exp_pos (-1)))] with x hx
    have hn : ‖x‖≤δ*Real.exp (-1) := (by simpa only [mem_ball,dist_zero_right] using hx : ‖x‖<δ*Real.exp (-1)).le
    simp [mixedDensity,cutoffWeight_inner hδ hn]
  · have hl : ContinuousAt (fun x : ℂ => logRadius δ ‖x‖) x :=
      (continuous_norm.continuousAt.div_const δ).log (div_ne_zero (norm_ne_zero_iff.mpr hx) hδ.ne')
    have hd : ContinuousAt (fun x : ℂ => (a.re*x.re+a.im*x.im)/‖x‖) x := by
      apply ContinuousAt.div _ continuous_norm.continuousAt (norm_ne_zero_iff.mpr hx)
      fun_prop
    exact ((cutoffWeight_continuous hδ).continuousAt.mul (mode_continuous hδ).continuousAt).mul
      ((hv.continuousAt.comp hl).mul hd)

theorem mixed_compactSupport {δ : ℝ} (hδ : 0<δ) (v : ℝ → ℝ) (a : ℂ) :
    HasCompactSupport (mixedDensity δ v a) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℂ) (δ*Real.exp 1))
  intro x hx
  have hn : δ*Real.exp 1≤‖x‖ := (by simpa only [mem_closedBall,dist_zero_right,not_le] using hx : δ*Real.exp 1<‖x‖).le
  simp [mixedDensity,cutoffWeight_outer hδ hn]

theorem mixed_integrable {δ : ℝ} (hδ : 0<δ) {v : ℝ → ℝ} (hv : Continuous v) (a : ℂ) :
    Integrable (mixedDensity δ v a) :=
  (mixed_continuous hδ hv a).integrable_of_hasCompactSupport (mixed_compactSupport hδ v a)

end PDELibNextR12.PhysicalScaleMoments
