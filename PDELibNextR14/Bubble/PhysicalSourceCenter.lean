import PDELibNextR14.Bubble.PhysicalWeakSource
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The actual continuous center extension of the physical high source

Original private PDELib R14 proofs by OpenAI Codex, 2026. The zero center limit
is derived from actual angular integrals of a continuous source, after removal
of its mean and first harmonics. No decay assumption or removable-singularity
weak PDE theorem is inserted. Inherited authors and private scope are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR14.PhysicalSourceCenter
open PDELibNextR8.FourierSource
open PhysicalWeakGeometry

/-- Actual unweighted Fourier coefficient on a physical circle of radius R. -/
def radiusCoefficient (ξ : ℂ) (F : ℂ → ℝ) (k : ℝ → ℝ) (R : ℝ) : ℝ :=
  (1/Real.pi)*∫ θ in (0:ℝ)..2*Real.pi,
    F (ξ+(R:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))*k θ

theorem radiusCoefficient_continuous (ξ : ℂ) {F : ℂ → ℝ} (hF : Continuous F)
    {k : ℝ → ℝ} (hk : Continuous k) : Continuous (radiusCoefficient ξ F k) := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      F (ξ+(p.1:ℂ)*Complex.exp ((p.2:ℂ)*Complex.I))*k p.2) := by fun_prop
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 (2*Real.pi))

@[simp] theorem radiusCoefficient_zero_mean (ξ : ℂ) (F : ℂ → ℝ) :
    radiusCoefficient ξ F (fun _ => 1) 0=2*F ξ := by
  simp [radiusCoefficient]
  field_simp

@[simp] theorem radiusCoefficient_zero_cos (ξ : ℂ) (F : ℂ → ℝ) :
    radiusCoefficient ξ F Real.cos 0=0 := by
  simp only [radiusCoefficient,Complex.ofReal_zero,zero_mul,add_zero,
    intervalIntegral.integral_const_mul,integral_cos,Real.sin_two_pi,Real.sin_zero,sub_self,mul_zero]

@[simp] theorem radiusCoefficient_zero_sin (ξ : ℂ) (F : ℂ → ℝ) :
    radiusCoefficient ξ F Real.sin 0=0 := by
  simp only [radiusCoefficient,Complex.ofReal_zero,zero_mul,add_zero,
    intervalIntegral.integral_const_mul,integral_sin,Real.cos_zero,Real.cos_two_pi,sub_self,mul_zero]

theorem angularSource_radius (δ : ℝ) (ξ : ℂ) (F : ℂ → ℝ) (k : ℝ → ℝ) (t : ℝ) :
    angularSource δ ξ F k t=(δ*Real.exp t)^2*radiusCoefficient ξ F k (δ*Real.exp t) := by
  unfold angularSource radiusCoefficient circlePoint
  simp only [Complex.ofReal_mul,mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem cartesianSource_eq {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (F : ℂ → ℝ)
    {x : ℂ} (hx : x≠ξ) : cartesianSource δ ξ F x=
    F x-(radiusCoefficient ξ F (fun _ => 1) ‖x-ξ‖/2+
      radiusCoefficient ξ F Real.cos ‖x-ξ‖*((x-ξ).re/‖x-ξ‖)+
      radiusCoefficient ξ F Real.sin ‖x-ξ‖*((x-ξ).im/‖x-ξ‖)) := by
  have hn : ‖x-ξ‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hpos : 0<‖x-ξ‖/δ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) hδ
  have E : δ*Real.exp (logRadius δ ξ x)=‖x-ξ‖ := by
    rw [logRadius,Real.exp_log hpos];field_simp
  unfold cartesianSource
  simp_rw [angularSource_radius,E]
  field_simp

private theorem real_direction_bound (ξ x : ℂ) : |(x-ξ).re/‖x-ξ‖|≤1 := by
  rw [abs_div,abs_of_nonneg (norm_nonneg _)]
  exact div_le_one_of_le₀ (Complex.abs_re_le_norm _) (norm_nonneg _)

private theorem imag_direction_bound (ξ x : ℂ) : |(x-ξ).im/‖x-ξ‖|≤1 := by
  rw [abs_div,abs_of_nonneg (norm_nonneg _)]
  exact div_le_one_of_le₀ (Complex.abs_im_le_norm _) (norm_nonneg _)

/-- The removed mean and first modes force the true high source to vanish at
its center; no rate beyond continuity of F is assumed. -/
theorem cartesianSource_limit {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {F : ℂ → ℝ} (hF : Continuous F) :
    Tendsto (cartesianSource δ ξ F) (𝓝[≠] ξ) (𝓝 0) := by
  have hr : Tendsto (fun x : ℂ => ‖x-ξ‖) (𝓝[≠] ξ) (𝓝 0) := by
    simpa only [sub_self,norm_zero] using
      ((by fun_prop : Continuous (fun x : ℂ => ‖x-ξ‖)).continuousAt (x:=ξ) |>.tendsto.mono_left nhdsWithin_le_nhds)
  have hm : Tendsto (fun x : ℂ => radiusCoefficient ξ F (fun _ => 1) ‖x-ξ‖/2)
      (𝓝[≠] ξ) (𝓝 (F ξ)) := by
    simpa only [Function.comp_def,radiusCoefficient_zero_mean,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] using
      ((radiusCoefficient_continuous ξ hF (continuous_const (y:=(1:ℝ)))).continuousAt.tendsto.comp hr).div_const 2
  have hc : Tendsto (fun x : ℂ => radiusCoefficient ξ F Real.cos ‖x-ξ‖)
      (𝓝[≠] ξ) (𝓝 0) := by
    simpa only [Function.comp_def,radiusCoefficient_zero_cos] using
      (radiusCoefficient_continuous ξ hF Real.continuous_cos).continuousAt.tendsto.comp hr
  have hs : Tendsto (fun x : ℂ => radiusCoefficient ξ F Real.sin ‖x-ξ‖)
      (𝓝[≠] ξ) (𝓝 0) := by
    simpa only [Function.comp_def,radiusCoefficient_zero_sin] using
      (radiusCoefficient_continuous ξ hF Real.continuous_sin).continuousAt.tendsto.comp hr
  have hc' : Tendsto (fun x : ℂ => radiusCoefficient ξ F Real.cos ‖x-ξ‖*((x-ξ).re/‖x-ξ‖))
      (𝓝[≠] ξ) (𝓝 0) := by
    apply squeeze_zero_norm' _ hc.norm
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (real_direction_bound ξ x)
  have hs' : Tendsto (fun x : ℂ => radiusCoefficient ξ F Real.sin ‖x-ξ‖*((x-ξ).im/‖x-ξ‖))
      (𝓝[≠] ξ) (𝓝 0) := by
    apply squeeze_zero_norm' _ hs.norm
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (imag_direction_bound ξ x)
  have HH := (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub ((hm.add hc').add hs')
  have H0 : Tendsto (fun x : ℂ => F x-(radiusCoefficient ξ F (fun _ => 1) ‖x-ξ‖/2+
      radiusCoefficient ξ F Real.cos ‖x-ξ‖*((x-ξ).re/‖x-ξ‖)+
      radiusCoefficient ξ F Real.sin ‖x-ξ‖*((x-ξ).im/‖x-ξ‖))) (𝓝[≠] ξ) (𝓝 0) := by
    simpa only [add_zero,sub_self] using HH
  apply H0.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (cartesianSource_eq hδ ξ F hx).symm

/-- The actual high source, continuously completed by its proved center value. -/
def source (δ : ℝ) (ξ : ℂ) (F : ℂ → ℝ) : ℂ → ℝ :=
  Function.update (cartesianSource δ ξ F) ξ 0

@[simp] theorem source_center (δ : ℝ) (ξ : ℂ) (F : ℂ → ℝ) : source δ ξ F ξ=0 := by
  simp [source]

theorem source_off_center (δ : ℝ) (ξ : ℂ) (F : ℂ → ℝ) {x : ℂ} (hx : x≠ξ) :
    source δ ξ F x=cartesianSource δ ξ F x := by simp [source,hx]

theorem source_continuous {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (F : C(ℂ,ℝ)) :
    Continuous (source δ ξ F) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=ξ
  · subst x
    rw [source,continuousAt_update_same]
    exact cartesianSource_limit hδ ξ F.continuous
  · rw [source,continuousAt_update_of_ne hx]
    exact cartesianSource_continuousAt hδ ξ F hx

open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 WeightedSource LocalFourierSource

/-- Completion commutes with agreement with the original source on every
contained physical circle, including the now explicitly fixed center. -/
theorem physical_source_eq (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {x : ℂ} (hx : x∈Metric.closedBall ξ (δ*Real.exp T)) :
    source δ ξ (physicalData D (δ^2) ξ S) x=
      source δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) x := by
  by_cases he : x=ξ
  · subst x;simp only [source_center]
  · rw [source_off_center δ ξ _ he,source_off_center δ ξ _ he]
    exact (PhysicalWeakSource.source_agrees D hδ ξ S hball hr he hx).symm

/-- Actual source completion is continuous on the closed physical disk. -/
theorem physical_source_continuousOn (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) :
    ContinuousOn (source δ ξ (physicalData D (δ^2) ξ S))
      (Metric.closedBall ξ (δ*Real.exp T)) := by
  apply (source_continuous hδ ξ (extension D (sq_pos_of_pos hδ) ξ S hball)).continuousOn.congr
  intro x hx
  exact physical_source_eq D hδ ξ S hball hr hx

/-- The full pairing density agrees with a globally continuous extension,
even when the physical test support contains the center. -/
theorem physical_density_eq (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ}
    (hfdisk : tsupport f ⊆ Metric.closedBall ξ (δ*Real.exp T)) :
    (fun x => source δ ξ (physicalData D (δ^2) ξ S) x*f x)=
      (fun x => source δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) x*f x) := by
  funext x
  by_cases hx : x∈tsupport f
  · rw [physical_source_eq D hδ ξ S hball hr (hfdisk hx)]
  · simp only [image_eq_zero_of_notMem_tsupport hx,mul_zero]

/-- Genuine integrability of the completed original-source pairing, without
requiring the test to avoid the center. This is not a weak PDE identity. -/
theorem physical_density_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (hfdisk : tsupport f ⊆ Metric.closedBall ξ (δ*Real.exp T)) :
    Integrable (fun x => source δ ξ (physicalData D (δ^2) ξ S) x*f x) := by
  rw [physical_density_eq D hδ ξ S hball hr hfdisk]
  exact ((source_continuous hδ ξ (extension D (sq_pos_of_pos hδ) ξ S hball)).mul hf).integrable_of_hasCompactSupport hs.mul_left

end PDELibNextR14.PhysicalSourceCenter
