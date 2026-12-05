import PDELibNextR16.Bubble.TranslationLinear
import PDELibNextR13.Bubble.ScaleCartesian

/-!
# Actual cross-moments between the physical scale and translation channels

Private PDELib R16 proofs by OpenAI Codex. These are volume integrals of the
same constructed fields and annular Jacobi weights. Genuine compact-support
integrability is proved separately. Central reflection gives the radial-dipole
cancellation without dividing by the scale Jacobi mode at its zero circle.
Inherited authorship and personal research-use restrictions are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR16.ChannelMomentsLow
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR10.PhysicalOrthogonality (logRadius cutoffWeight)
open PDELibNextR10.PhysicalSupport (cutoffWeight_continuous cutoffWeight_inner cutoffWeight_outer)
open PDELibNextR11.PhysicalTranslations (dipole)
open PDELibNextR13

/-- An actual radial factor paired with a dipole under the fixed annular weight. -/
def radialDipoleDensity (δ : ℝ) (u v : ℝ → ℝ) (a x : ℂ) : ℝ :=
  cutoffWeight δ x*u (logRadius δ ‖x‖)*dipole δ v a x

theorem radialDipole_continuous {δ : ℝ} (hδ : 0<δ) {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (a : ℂ) :
    Continuous (radialDipoleDensity δ u v a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    apply (continuousAt_const : ContinuousAt (fun _ : ℂ => (0:ℝ)) 0).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (mul_pos hδ (Real.exp_pos (-1)))] with x hx
    have hn : ‖x‖≤δ*Real.exp (-1) :=
      (by simpa only [mem_ball,dist_zero_right] using hx : ‖x‖<δ*Real.exp (-1)).le
    simp [radialDipoleDensity,cutoffWeight_inner hδ hn]
  · have hl : ContinuousAt (fun x : ℂ => logRadius δ ‖x‖) x :=
      (continuous_norm.continuousAt.div_const δ).log (div_ne_zero (norm_ne_zero_iff.mpr hx) hδ.ne')
    have hd : ContinuousAt (fun x : ℂ => (a.re*x.re+a.im*x.im)/‖x‖) x := by
      apply ContinuousAt.div _ continuous_norm.continuousAt (norm_ne_zero_iff.mpr hx)
      fun_prop
    exact ((cutoffWeight_continuous hδ).continuousAt.mul (hu.continuousAt.comp hl)).mul
      ((hv.continuousAt.comp hl).mul hd)

theorem radialDipole_compactSupport {δ : ℝ} (hδ : 0<δ) (u v : ℝ → ℝ) (a : ℂ) :
    HasCompactSupport (radialDipoleDensity δ u v a) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℂ) (δ*Real.exp 1))
  intro x hx
  have hn : δ*Real.exp 1≤‖x‖ :=
    (by simpa only [mem_closedBall,dist_zero_right,not_le] using hx : δ*Real.exp 1<‖x‖).le
  simp [radialDipoleDensity,cutoffWeight_outer hδ hn]

theorem radialDipole_integrable {δ : ℝ} (hδ : 0<δ) {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (a : ℂ) :
    Integrable (radialDipoleDensity δ u v a) :=
  (radialDipole_continuous hδ hu hv a).integrable_of_hasCompactSupport
    (radialDipole_compactSupport hδ u v a)

/-- The actual density is odd under central reflection. -/
theorem radialDipole_neg (δ : ℝ) (u v : ℝ → ℝ) (a x : ℂ) :
    radialDipoleDensity δ u v a (-x) = -radialDipoleDensity δ u v a x := by
  simp only [radialDipoleDensity,cutoffWeight,dipole,norm_neg,Complex.neg_re,Complex.neg_im]
  ring

theorem radialDipole_area_zero (δ : ℝ) (u v : ℝ → ℝ) (a : ℂ) :
    (∫x : ℂ,radialDipoleDensity δ u v a x)=0 := by
  have E := integral_neg_eq_self (μ:=volume) (radialDipoleDensity δ u v a)
  simp_rw [radialDipole_neg] at E
  rw [integral_neg] at E
  linarith

/-- Exact identity with the actual center-corrected scale field. The annular
weight kills the center, so the finite scale center value is not altered. -/
theorem scale_translation_density_eq (δ : ℝ) (ξ : ℂ) (T : ℝ) (g : ℝ → ℝ) (a x : ℂ) :
    cutoffWeight δ (x-ξ)*dipole δ PDELibNextR7.TranslationGreen.w a (x-ξ)*
      ScaleCartesian.field δ ξ T g x=
    radialDipoleDensity δ (ScaleOrthogonal.solution T g) PDELibNextR7.TranslationGreen.w a (x-ξ) := by
  by_cases hx : x=ξ
  · subst x;simp [cutoffWeight,radialDipoleDensity]
  · rw [ScaleCartesian.field_off_center δ ξ T g hx]
    unfold radialDipoleDensity logRadius
    ring

theorem scale_translation_integrable {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) (a : ℂ) :
    Integrable (fun x : ℂ => cutoffWeight δ (x-ξ)*
      dipole δ PDELibNextR7.TranslationGreen.w a (x-ξ)*ScaleCartesian.field δ ξ T g x) := by
  simp_rw [scale_translation_density_eq]
  simpa only [sub_eq_add_neg] using
    (radialDipole_integrable hδ (ScaleOrthogonal.solution_continuous T hg)
      PDELibNextR7.TranslationGreen.cw a).comp_add_right (-ξ)

/-- Every translation-direction moment of the actual scale field is zero. -/
theorem scale_translation_zero {δ : ℝ} (_hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    (g : ℝ → ℝ) (a : ℂ) :
    (∫x : ℂ, cutoffWeight δ (x-ξ)*dipole δ PDELibNextR7.TranslationGreen.w a (x-ξ)*
      ScaleCartesian.field δ ξ T g x)=0 := by
  simp_rw [scale_translation_density_eq]
  rw [integral_sub_right_eq_self]
  exact radialDipole_area_zero δ _ _ a

/-- Exact scalar-mode density of both physical translation channels. -/
theorem translation_scale_density_eq (δ : ℝ) (ξ : ℂ) (v₀ v₁ : ℝ → ℝ) (x : ℂ) :
    cutoffWeight δ (x-ξ)*PDELibNextR12.PhysicalScale.mode δ (x-ξ)*
      TranslationCartesian.field δ ξ v₀ v₁ x=
    PDELibNextR12.PhysicalScaleMoments.mixedDensity δ v₀ 1 (x-ξ)+
      PDELibNextR12.PhysicalScaleMoments.mixedDensity δ v₁ Complex.I (x-ξ) := by
  rw [TranslationCartesian.field_eq_existing]
  unfold PDELibNextR11.PhysicalTranslations.field PDELibNextR12.PhysicalScaleMoments.mixedDensity
  ring

theorem translation_scale_integrable {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {v₀ v₁ : ℝ → ℝ} (h₀ : Continuous v₀) (h₁ : Continuous v₁) :
    Integrable (fun x : ℂ => cutoffWeight δ (x-ξ)*PDELibNextR12.PhysicalScale.mode δ (x-ξ)*
      TranslationCartesian.field δ ξ v₀ v₁ x) := by
  simp_rw [translation_scale_density_eq]
  have I := (PDELibNextR12.PhysicalScaleMoments.mixed_integrable hδ h₀ (1:ℂ)).comp_add_right (-ξ)
  have J := (PDELibNextR12.PhysicalScaleMoments.mixed_integrable hδ h₁ Complex.I).comp_add_right (-ξ)
  simpa only [sub_eq_add_neg,Pi.add_def] using I.add J

/-- The actual two-translation field has zero scale moment. -/
theorem translation_scale_zero {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {v₀ v₁ : ℝ → ℝ} (h₀ : Continuous v₀) (h₁ : Continuous v₁) :
    (∫x : ℂ,cutoffWeight δ (x-ξ)*PDELibNextR12.PhysicalScale.mode δ (x-ξ)*
      TranslationCartesian.field δ ξ v₀ v₁ x)=0 := by
  simp_rw [translation_scale_density_eq]
  have I : Integrable (fun x : ℂ => PDELibNextR12.PhysicalScaleMoments.mixedDensity δ v₀ 1 (x-ξ)) := by
    simpa only [sub_eq_add_neg] using
      (PDELibNextR12.PhysicalScaleMoments.mixed_integrable hδ h₀ (1:ℂ)).comp_add_right (-ξ)
  have J : Integrable (fun x : ℂ => PDELibNextR12.PhysicalScaleMoments.mixedDensity δ v₁ Complex.I (x-ξ)) := by
    simpa only [sub_eq_add_neg] using
      (PDELibNextR12.PhysicalScaleMoments.mixed_integrable hδ h₁ Complex.I).comp_add_right (-ξ)
  rw [integral_add I J,integral_sub_right_eq_self,integral_sub_right_eq_self,
    PDELibNextR12.PhysicalScaleMoments.mixed_area_zero hδ,
    PDELibNextR12.PhysicalScaleMoments.mixed_area_zero hδ,add_zero]

/-- The original-domain translation solution satisfies the cross constraint. -/
theorem physical_translation_scale_zero (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) :
    (∫x : ℂ,cutoffWeight δ (x-ξ)*PDELibNextR12.PhysicalScale.mode δ (x-ξ)*
      TranslationCartesian.physicalField D hδ ξ S hball T x)=0 :=
  translation_scale_zero hδ ξ
    (PDELibNextR9.OrthogonalInverse.projected_continuous T
      (PDELibNextR11.TranslationDomain.data_continuous D hδ ξ S hball Real.continuous_cos))
    (PDELibNextR9.OrthogonalInverse.projected_continuous T
      (PDELibNextR11.TranslationDomain.data_continuous D hδ ξ S hball Real.continuous_sin))

theorem physical_translation_scale_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) :
    Integrable (fun x : ℂ => cutoffWeight δ (x-ξ)*PDELibNextR12.PhysicalScale.mode δ (x-ξ)*
      TranslationCartesian.physicalField D hδ ξ S hball T x) :=
  translation_scale_integrable hδ ξ
    (PDELibNextR9.OrthogonalInverse.projected_continuous T
      (PDELibNextR11.TranslationDomain.data_continuous D hδ ξ S hball Real.continuous_cos))
    (PDELibNextR9.OrthogonalInverse.projected_continuous T
      (PDELibNextR11.TranslationDomain.data_continuous D hδ ξ S hball Real.continuous_sin))

end PDELibNextR16.ChannelMomentsLow
