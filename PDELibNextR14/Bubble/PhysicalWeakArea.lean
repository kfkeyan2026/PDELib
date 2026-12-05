import PDELibNextR14.Bubble.PhysicalWeakGeometry

/-!
# Genuine area pairings of the actual high response and source

Original private PDELib R14 proofs by OpenAI Codex, 2026. Both Cartesian
pairings are continuous and compactly supported, so integrability is proved
before the actual logarithmic-polar substitution. No assumed PDE identity is
used here. Retain inherited PDELib/Mathlib author and private-use notices.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR14.PhysicalWeakArea
open PDELibNextR14.PhysicalWeakGeometry
open PDELibNextR13.PolarDifferential
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR9.LocalHighMode (coefficients)
open PDELibNextR10.HighHalfSeries
open PDELibNextR11 HighWeakTensor PhysicalWeakSource
open PDELibNextR12.GeneralWeakTest

theorem inverse_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    Integrable (fun x : ℂ => highField D hδ ξ T S hball x*adjoint δ ξ f x) :=
  (inverse_density_continuous D hδ ξ S hball hr hf hfdisk).integrable_of_hasCompactSupport
    (inverse_density_compact D hδ ξ T S hball hs)

theorem source_integrable {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (F : C(ℂ,ℝ))
    {f : ℂ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (hξ : ξ∉tsupport f) :
    Integrable (fun x : ℂ => cartesianSource δ ξ F x*f x) :=
  (source_density_continuous hδ ξ F hf hξ).integrable_of_hasCompactSupport
    (source_density_compact δ ξ F hs)

/-- The actual Cartesian high Green response pairing equals the one-period
cylinder adjoint pairing, with every Jacobian and normalization proved. -/
theorem inverse_area (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    (∫x : ℂ, highField D hδ ξ T S hball x*adjoint δ ξ f x)=
      ∫θ in Ioo (-Real.pi) Real.pi, ∫t : ℝ,
        (series T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) (t,θ)+
         series T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) (t,θ))*
          test (pullback δ ξ f) (t,θ) := by
  rw [PDELibNextR13.PolarArea.log_polar_area hδ ξ
    (inverse_density_continuous D hδ ξ S hball hr hf hfdisk)
    (inverse_density_compact D hδ ξ T S hball hs)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  apply integral_congr_ae
  filter_upwards [] with t
  rw [highField_pullback D hδ ξ T S hball t θ hθ,
    physical_adjoint_pullback hδ ξ hf]
  unfold adjoint
  ring

/-- The Cartesian source subtraction equals the one-period reconstructed high
source pairing. The same actual physical source is used on both sides. -/
theorem source_area {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (F : C(ℂ,ℝ))
    {f : ℂ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (hξ : ξ∉tsupport f) :
    (∫x : ℂ, cartesianSource δ ξ F x*f x)=
      ∫θ in Ioo (-Real.pi) Real.pi, ∫t : ℝ,
        highSource δ ξ F t θ*f (point δ ξ t θ) := by
  rw [PDELibNextR13.PolarArea.log_polar_area hδ ξ
    (source_density_continuous hδ ξ F hf hξ) (source_density_compact δ ξ F hs)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  apply integral_congr_ae
  filter_upwards [] with t
  rw [←mul_assoc,cartesianSource_pullback hδ ξ F t θ]

/-- True product integrability of the logarithmic-polar density on one period.
The compact annular support is derived from the physical density itself. -/
theorem log_density_integrable {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {F : ℂ → ℝ} (hF : Continuous F) (hs : HasCompactSupport F) (hξ : ξ∉tsupport F) :
    Integrable (fun z : ℝ × ℝ => (δ*Real.exp z.1)^2*F (point δ ξ z.1 z.2))
      (volume.prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
  obtain ⟨r₀,r₁,hr₀,hr₁,hann⟩ := PDELibNextR13.PolarSupport.physical_annulus hs hξ
  let L := PDELibNextR13.PolarSupport.logRadius δ r₀
  let U := PDELibNextR13.PolarSupport.logRadius δ r₁
  let K : Set (ℝ × ℝ) := Icc (L,-Real.pi) (U,Real.pi)
  let q : ℝ × ℝ → ℝ := fun z => (δ*Real.exp z.1)^2*F (point δ ξ z.1 z.2)
  have hq : Continuous q := by
    exact ((continuous_const.mul (Real.continuous_exp.comp continuous_fst)).pow 2).mul
      (hF.comp (point_contDiff δ ξ (n:=0)).continuous)
  have hiK : IntegrableOn q K := hq.continuousOn.integrableOn_compact isCompact_Icc
  have hi : Integrable (K.indicator q) :=
    (integrable_indicator_iff (isCompact_Icc.measurableSet : MeasurableSet K)).mpr hiK
  have hi' : IntegrableOn (K.indicator q) (univ ×ˢ Ioo (-Real.pi) Real.pi) := hi.integrableOn
  have H : IntegrableOn q (univ ×ˢ Ioo (-Real.pi) Real.pi) := by
    apply hi'.congr_fun _ (MeasurableSet.univ.prod measurableSet_Ioo)
    intro z hz
    by_cases hk : z∈K
    · exact indicator_of_mem hk _
    · rw [indicator_of_notMem hk]
      have hzq : q z=0 := by
        by_contra hn
        have hFz : F (point δ ξ z.1 z.2)≠0 := by
          intro he
          exact hn (by simp [q,he])
        have hb := PDELibNextR13.PolarSupport.pullback_radial_support hδ hr₀ hr₁ ξ F hann
          (subset_tsupport (pullback δ ξ F) hFz)
        exact hk ⟨⟨hb.1,hz.2.1.le⟩,⟨hb.2,hz.2.2.le⟩⟩
      exact hzq.symm
  simpa only [IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict,
    Measure.restrict_univ] using H

/-- Area substitution with radial integration outermost; the Fubini step is
supported by independently proved product integrability. -/
theorem log_area_tfirst {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {F : ℂ → ℝ} (hF : Continuous F) (hs : HasCompactSupport F) (hξ : ξ∉tsupport F) :
    (∫x : ℂ, F x)=∫t : ℝ, ∫θ in Ioo (-Real.pi) Real.pi,
      (δ*Real.exp t)^2*F (point δ ξ t θ) := by
  rw [PDELibNextR13.PolarArea.log_polar_area hδ ξ hF hs]
  exact (integral_integral_swap (log_density_integrable hδ ξ hF hs hξ)).symm

theorem inverse_area_tfirst (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) (hξ : ξ∉tsupport f)
    (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    (∫x : ℂ, highField D hδ ξ T S hball x*adjoint δ ξ f x)=
      ∫t : ℝ, ∫θ in Ioo (-Real.pi) Real.pi,
        (series T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) (t,θ)+
         series T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) (t,θ))*
          test (pullback δ ξ f) (t,θ) := by
  rw [log_area_tfirst hδ ξ
    (inverse_density_continuous D hδ ξ S hball hr hf hfdisk)
    (inverse_density_compact D hδ ξ T S hball hs)
    (fun he => hξ (adjoint_support δ ξ f (tsupport_mul_subset_right he)))]
  apply integral_congr_ae
  filter_upwards [] with t
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  dsimp only
  rw [highField_pullback D hδ ξ T S hball t θ hθ,
    physical_adjoint_pullback hδ ξ hf]
  unfold adjoint
  ring

theorem source_area_tfirst {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (F : C(ℂ,ℝ))
    {f : ℂ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (hξ : ξ∉tsupport f) :
    (∫x : ℂ, cartesianSource δ ξ F x*f x)=
      ∫t : ℝ, ∫θ in Ioo (-Real.pi) Real.pi,
        highSource δ ξ F t θ*f (point δ ξ t θ) := by
  rw [log_area_tfirst hδ ξ
    (source_density_continuous hδ ξ F hf hξ) (source_density_compact δ ξ F hs)
    (fun he => hξ (tsupport_mul_subset_right he))]
  apply integral_congr_ae
  filter_upwards [] with t
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  dsimp only
  rw [←mul_assoc,cartesianSource_pullback hδ ξ F t θ]

end PDELibNextR14.PhysicalWeakArea
