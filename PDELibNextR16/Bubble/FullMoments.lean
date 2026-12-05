import PDELibNextR16.Bubble.FullLinear
import PDELibNextR16.Bubble.ChannelMomentsLow
import PDELibNextR16.Bubble.ChannelMomentsHigh

/-!
# Three genuine physical moments of the assembled local inverse field

Original private PDELib R16 implementation by OpenAI Codex. The actual scale,
two-translation and convergent high-frequency fields have common zero moments
against the same annular scale and Cartesian translation Jacobi weights. Each
integral is genuinely integrable before finite-sum linearity is applied. This
records three concrete constraints; it does not assert a topological direct-sum
decomposition or a general noncircular-domain complement inverse.
Inherited authorship, provenance and personal research-use restrictions remain.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR16.FullMoments
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8
open PDELibNextR10.PhysicalOrthogonality (cutoffWeight)
open PDELibNextR11.PhysicalTranslations (dipole)
open PDELibNextR13.ScaleResolvent (threshold threshold_ge_eight)
open FullLinear (fullField)

private theorem threshold_large {T : ℝ} (hT : threshold≤T) : 1<T := by
  linarith [threshold_ge_eight]

/-- Integrability of every translation-direction moment of the true translation field. -/
theorem translation_own_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (a : ℂ) :
    Integrable (fun x : ℂ => cutoffWeight δ (x-ξ)*dipole δ PDELibNextR7.TranslationGreen.w a (x-ξ)*
      TranslationCartesian.physicalField D hδ ξ S hball T x) := by
  unfold TranslationCartesian.physicalField
  simp_rw [TranslationCartesian.field_eq_existing]
  change Integrable (fun x : ℂ => PDELibNextR11.PhysicalTranslations.fieldDensity δ
    (PDELibNextR11.TranslationDomain.solution D hδ ξ S hball T Real.cos)
    (PDELibNextR11.TranslationDomain.solution D hδ ξ S hball T Real.sin) a (x-ξ))
  have H := PDELibNextR11.PhysicalTranslations.fieldDensity_integrable hδ
    (PDELibNextR9.OrthogonalInverse.projected_continuous T
      (PDELibNextR11.TranslationDomain.data_continuous D hδ ξ S hball Real.continuous_cos))
    (PDELibNextR9.OrthogonalInverse.projected_continuous T
      (PDELibNextR11.TranslationDomain.data_continuous D hδ ξ S hball Real.continuous_sin)) a
  simpa only [sub_eq_add_neg,PDELibNextR11.TranslationDomain.solution] using H.comp_add_right (-ξ)

/-- Actual two-direction orthogonality, inherited from the constructed Green profiles. -/
theorem translation_own_zero (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (hT : 1≤T) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (a : ℂ) :
    (∫x : ℂ,cutoffWeight δ (x-ξ)*dipole δ PDELibNextR7.TranslationGreen.w a (x-ξ)*
      TranslationCartesian.physicalField D hδ ξ S hball T x)=0 := by
  unfold TranslationCartesian.physicalField
  simp_rw [TranslationCartesian.field_eq_existing]
  exact PDELibNextR11.PhysicalTranslations.projected_field_area_zero hδ hT
    (PDELibNextR11.TranslationDomain.data_continuous D hδ ξ S hball Real.continuous_cos)
    (PDELibNextR11.TranslationDomain.data_continuous D hδ ξ S hball Real.continuous_sin) ξ a

/-- The assembled field has a genuine integrable physical scale moment. -/
theorem scale_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (hT : threshold≤T) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) :
    Integrable (fun x : ℂ => cutoffWeight δ (x-ξ)*PDELibNextR12.PhysicalScale.mode δ (x-ξ)*
      fullField D hδ ξ T S hball x) := by
  simp only [fullField,mul_add]
  exact ((PDELibNextR13.ScaleCartesian.field_moment_integrable hδ ξ T
    (PDELibNextR12.ScaleDomain.mean_continuous D hδ ξ S hball)).add
    (ChannelMomentsLow.physical_translation_scale_integrable D hδ ξ S hball)).add
    (ChannelMomentsHigh.scale_integrable D hδ (threshold_large hT) ξ S hball hr)

/-- The same actual assembled field satisfies the physical scale constraint. -/
theorem scale_zero (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (hT : threshold≤T) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) :
    (∫x : ℂ,cutoffWeight δ (x-ξ)*PDELibNextR12.PhysicalScale.mode δ (x-ξ)*
      fullField D hδ ξ T S hball x)=0 := by
  have H₀ := PDELibNextR13.ScaleCartesian.field_moment_integrable hδ ξ T
    (PDELibNextR12.ScaleDomain.mean_continuous D hδ ξ S hball)
  have H₁ := ChannelMomentsLow.physical_translation_scale_integrable (T:=T) D hδ ξ S hball
  have H₂ := ChannelMomentsHigh.scale_integrable D hδ (threshold_large hT) ξ S hball hr
  simp only [fullField,mul_add]
  have H₀₁ := H₀.add H₁
  dsimp only [Pi.add_def] at H₀₁
  rw [integral_add H₀₁ H₂,integral_add H₀ H₁,
    PDELibNextR13.ScaleCartesian.field_area_orthogonal hδ ξ hT
      (PDELibNextR12.ScaleDomain.mean_continuous D hδ ξ S hball),
    ChannelMomentsLow.physical_translation_scale_zero D hδ ξ S hball,
    ChannelMomentsHigh.scale_zero D hδ (threshold_large hT) ξ S hball hr]
  norm_num

/-- Both actual Cartesian translation moments of the assembled field are integrable. -/
theorem translation_integrable (b : Bool) (D : Domain) {δ r T : ℝ}
    (hδ : 0<δ) (hT : threshold≤T) (ξ : ℂ) (S : WeightedSource.Space D)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r) :
    Integrable (fun x : ℂ => TranslationWeakProfile.corrector b δ ξ x*
      fullField D hδ ξ T S hball x) := by
  simp only [fullField,mul_add]
  exact ((ChannelMomentsLow.scale_translation_integrable hδ ξ T
    (PDELibNextR12.ScaleDomain.mean_continuous D hδ ξ S hball) (if b then 1 else Complex.I)).add
    (translation_own_integrable D hδ ξ S hball (if b then 1 else Complex.I))).add
    (ChannelMomentsHigh.translation_integrable b D hδ (threshold_large hT) ξ S hball hr)

/-- Both basis translation constraints hold for the same actual assembled field. -/
theorem translation_zero (b : Bool) (D : Domain) {δ r T : ℝ}
    (hδ : 0<δ) (hT : threshold≤T) (ξ : ℂ) (S : WeightedSource.Space D)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r) :
    (∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*fullField D hδ ξ T S hball x)=0 := by
  have H₀ := ChannelMomentsLow.scale_translation_integrable hδ ξ T
    (PDELibNextR12.ScaleDomain.mean_continuous D hδ ξ S hball) (if b then 1 else Complex.I)
  have H₁ := translation_own_integrable (T:=T) D hδ ξ S hball (if b then 1 else Complex.I)
  have H₂ := ChannelMomentsHigh.translation_integrable b D hδ (threshold_large hT) ξ S hball hr
  change Integrable (fun x : ℂ => TranslationWeakProfile.corrector b δ ξ x*
    PDELibNextR13.ScaleCartesian.field δ ξ T (PDELibNextR12.ScaleDomain.meanData D hδ ξ S hball) x) at H₀
  change Integrable (fun x : ℂ => TranslationWeakProfile.corrector b δ ξ x*
    TranslationCartesian.physicalField D hδ ξ S hball T x) at H₁
  have H₀₁ := H₀.add H₁
  dsimp only [Pi.add_def] at H₀₁
  simp only [fullField,mul_add]
  rw [integral_add H₀₁ H₂,integral_add H₀ H₁]
  change (∫x : ℂ,cutoffWeight δ (x-ξ)*dipole δ PDELibNextR7.TranslationGreen.w
    (if b then 1 else Complex.I) (x-ξ)*PDELibNextR13.ScaleCartesian.field δ ξ T
      (PDELibNextR12.ScaleDomain.meanData D hδ ξ S hball) x)+
    (∫x : ℂ,cutoffWeight δ (x-ξ)*dipole δ PDELibNextR7.TranslationGreen.w
      (if b then 1 else Complex.I) (x-ξ)*TranslationCartesian.physicalField D hδ ξ S hball T x)+
    (∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*
      PDELibNextR14.PhysicalWeakGeometry.highField D hδ ξ T S hball x)=0
  rw [ChannelMomentsLow.scale_translation_zero hδ ξ T _ _,
    translation_own_zero D hδ (threshold_large hT).le ξ S hball _,
    ChannelMomentsHigh.translation_zero b D hδ (threshold_large hT) ξ S hball hr]
  norm_num

end PDELibNextR16.FullMoments
