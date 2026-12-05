import PDELibNextR16.Bubble.ChannelMomentsSeries
import PDELibNextR16.Bubble.ScaleWeakData
import PDELibNextR16.Bubble.TranslationWeakProfile
import PDELibNextR11.Bubble.PhysicalTranslations
import PDELibNextR14.Bubble.PhysicalWeakArea

/-!
# Genuine planar moments of the actual high Green field

Original private PDELib R16 proofs, OpenAI Codex. Compact annular Jacobi
weights are truly integrable against the actual high field. Angular dominated
convergence and the exact logarithmic-polar area identity prove that all three
low moments vanish. No orthogonality or complement membership is assumed.
Inherited authorship, source notices and personal research-use scope retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR16.ChannelMomentsHigh
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR9.LocalHighMode (coefficients coefficients_continuous coefficient_bound)
open PDELibNextR10 HighHalfSeries PhysicalOrthogonality PhysicalSupport
open PDELibNextR11 HighWeakTensor
open PDELibNextR13.PolarDifferential
open PDELibNextR14 PhysicalWeakGeometry PhysicalWeakArea

private theorem angular_cont_integrable {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    IntegrableOn ψ (Ioo (-Real.pi) Real.pi) :=
  (hψ.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    (show Ioo (-Real.pi) Real.pi ⊆ Icc (-Real.pi) Real.pi from fun _ h => ⟨h.1.le,h.2.le⟩)

theorem physical_angular_zero (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hz : ∀b k, (∫θ in Ioo (-Real.pi) Real.pi,angularFamily b k θ*ψ θ)=0) :
    (∫θ in Ioo (-Real.pi) Real.pi,
      (series T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) (t,θ)+
       series T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) (t,θ))*ψ θ)=0 := by
  have HC (b : Bool) : ∀k, Continuous (coefficients D hδ ξ S hball (angularFamily b) k) := coefficients_continuous D hδ ξ S hball
    (fun k => (angular_contDiff b ((k:ℝ)+2)).continuous)
  have HB (b : Bool) : ∀k s, s≤T → |coefficients D hδ ξ S hball (angularFamily b) k s|≤2*‖S‖ :=
    fun k s hs => coefficient_bound D hδ ξ S hball hr hs _
      (fun θ _ => angular_bound b ((k:ℝ)+2) θ)
  simp only [add_mul]
  rw [integral_add
    (ChannelMomentsSeries.series_test_integrable true (by positivity) (HC true) (HB true) ht hψ)
    (ChannelMomentsSeries.series_test_integrable false (by positivity) (HC false) (HB false) ht hψ),
    ChannelMomentsSeries.series_test_zero true (by positivity) (HC true) (HB true) ht hψ (hz true),
    ChannelMomentsSeries.series_test_zero false (by positivity) (HC false) (HB false) ht hψ (hz false),zero_add]

/-- Actual integrability before the planar moment is evaluated. -/
theorem weighted_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {q : ℂ → ℝ} (hq : Continuous q) (hs : HasCompactSupport q)
    (hsub : tsupport q ⊆ Metric.ball ξ (δ*Real.exp T)) :
    Integrable (fun x => q x*highField D hδ ξ T S hball x) := by
  have hc : Continuous (fun x => highField D hδ ξ T S hball x*q x) := by
    apply continuous_mul_on_support hq
    intro x hx
    exact (PDELibNextR12.PeriodicCartesian.physical_continuousAt true D hδ ξ S hball hr (hsub hx)).add
      (PDELibNextR12.PeriodicCartesian.physical_continuousAt false D hδ ξ S hball hr (hsub hx))
  simpa only [mul_comm] using hc.integrable_of_hasCompactSupport hs.mul_left

/-- A compact annular weight with a genuine low angular factor has zero
pairing with the actual infinite high field. -/
theorem weighted_zero (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {q : ℂ → ℝ} (hq : Continuous q) (hs : HasCompactSupport q)
    (hξ : ξ∉tsupport q) (hsub : tsupport q ⊆ Metric.ball ξ (δ*Real.exp T))
    (a : ℝ → ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hz : ∀b k, (∫θ in Ioo (-Real.pi) Real.pi,angularFamily b k θ*ψ θ)=0)
    (hqp : ∀t θ, (δ*Real.exp t)^2*q (point δ ξ t θ)=a t*ψ θ) :
    (∫x : ℂ,q x*highField D hδ ξ T S hball x)=0 := by
  have hc : Continuous (fun x => highField D hδ ξ T S hball x*q x) := by
    apply continuous_mul_on_support hq
    intro x hx
    exact (PDELibNextR12.PeriodicCartesian.physical_continuousAt true D hδ ξ S hball hr (hsub hx)).add
      (PDELibNextR12.PeriodicCartesian.physical_continuousAt false D hδ ξ S hball hr (hsub hx))
  have hc' : Continuous (fun x => q x*highField D hδ ξ T S hball x) := by simpa only [mul_comm] using hc
  rw [log_area_tfirst hδ ξ hc' hs.mul_right (fun hx => hξ (tsupport_mul_subset_left hx))]
  calc
    _ = ∫_t : ℝ,(0:ℝ) := by
      apply integral_congr_ae
      filter_upwards [] with t
      by_cases ht : t≤T
      · have E : (∫θ in Ioo (-Real.pi) Real.pi,
            (δ*Real.exp t)^2*(q (point δ ξ t θ)*highField D hδ ξ T S hball (point δ ξ t θ)))=
          a t*(∫θ in Ioo (-Real.pi) Real.pi,
            (series T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) (t,θ)+
             series T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) (t,θ))*ψ θ) := by
          rw [←integral_const_mul]
          apply setIntegral_congr_fun measurableSet_Ioo
          intro θ hθ
          dsimp only
          rw [highField_pullback D hδ ξ T S hball t θ hθ,←mul_assoc,hqp]
          ring
        rw [E,physical_angular_zero D hδ ξ S hball hr ht hψ hz,mul_zero]
      · have Z (θ : ℝ) : q (point δ ξ t θ)=0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hh
          have H := hsub hh
          simp only [Metric.mem_ball,dist_eq_norm] at H
          rw [PhysicalWeakGeometry.point_distance hδ] at H
          exact ht (Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hδ).mp H.le))
        simp only [Z,zero_mul,mul_zero,integral_zero]
    _ = 0 := by simp

/-- Annular cutoff multiplication has a true compact support avoiding ξ. -/
theorem cutoff_support {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (φ : ℂ → ℝ) :
    tsupport (fun x => cutoffWeight δ (x-ξ)*φ x) ⊆ Metric.closedBall ξ (δ*Real.exp 1) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra H
  have hn : δ*Real.exp 1≤‖x-ξ‖ := le_of_lt (by simpa only [Metric.mem_closedBall,dist_eq_norm,not_le] using H)
  exact hx (by simp only [cutoffWeight_outer hδ hn,zero_mul])

theorem cutoff_compact {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (φ : ℂ → ℝ) :
    HasCompactSupport (fun x => cutoffWeight δ (x-ξ)*φ x) :=
  (isCompact_closedBall ξ (δ*Real.exp 1)).of_isClosed_subset
    (isClosed_tsupport _) (cutoff_support hδ ξ φ)

theorem cutoff_away {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (φ : ℂ → ℝ) :
    ξ∉tsupport (fun x => cutoffWeight δ (x-ξ)*φ x) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [Metric.ball_mem_nhds ξ (mul_pos hδ (Real.exp_pos (-1)))] with x hx
  have hn : ‖x-ξ‖≤δ*Real.exp (-1) := (by simpa only [Metric.mem_ball,dist_eq_norm] using hx : ‖x-ξ‖<δ*Real.exp (-1)).le
  simp only [cutoffWeight_inner hδ hn,zero_mul,Pi.zero_apply]

theorem cutoff_subdisk {δ T : ℝ} (hδ : 0<δ) (hT : 1<T) (ξ : ℂ) (φ : ℂ → ℝ) :
    tsupport (fun x => cutoffWeight δ (x-ξ)*φ x) ⊆ Metric.ball ξ (δ*Real.exp T) := by
  intro x hx
  have H := cutoff_support hδ ξ φ hx
  simp only [Metric.mem_closedBall,dist_eq_norm] at H
  simpa only [Metric.mem_ball,dist_eq_norm] using H.trans_lt (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hT) hδ)

/-- The actual scale-annulus moment of the high field vanishes. -/
theorem scale_zero (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (hT : 1<T) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) :
    (∫x : ℂ,cutoffWeight δ (x-ξ)*PDELibNextR12.PhysicalScale.mode δ (x-ξ)*
      highField D hδ ξ T S hball x)=0 := by
  apply weighted_zero D hδ ξ S hball hr (ScaleWeakData.correctionSource_continuous hδ ξ)
    (cutoff_compact hδ ξ _) (cutoff_away hδ ξ _) (cutoff_subdisk hδ hT ξ _)
    PDELibNextR12.ScaleSource.source (ψ:=fun _ => 1) continuous_const
  · intro b k
    simpa only [mul_one] using ChannelMomentsAngular.high_mean_zero b k
  · intro t θ
    simpa only [mul_one] using ScaleWeakData.correctionSource_pullback hδ ξ t θ

theorem scale_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (hT : 1<T) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) :
    Integrable (fun x : ℂ => cutoffWeight δ (x-ξ)*PDELibNextR12.PhysicalScale.mode δ (x-ξ)*
      highField D hδ ξ T S hball x) :=
  weighted_integrable D hδ ξ S hball hr (ScaleWeakData.correctionSource_continuous hδ ξ)
    (cutoff_compact hδ ξ _) (cutoff_subdisk hδ hT ξ _)

/-- Either actual Cartesian translation-annulus moment of the high field vanishes. -/
theorem translation_zero (b : Bool) (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (hT : 1<T) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) :
    (∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*highField D hδ ξ T S hball x)=0 := by
  apply weighted_zero D hδ ξ S hball hr (TranslationWeakProfile.corrector_continuous b hδ ξ)
    (TranslationWeakProfile.corrector_compactSupport b hδ ξ) (cutoff_away hδ ξ _)
    (cutoff_subdisk hδ hT ξ _) PDELibNextR7.TranslationCutoff.source
    (angular_contDiff b 1).continuous
  · intro c k
    exact ChannelMomentsAngular.high_first_zero c b k
  · exact TranslationWeakProfile.corrector_pullback b hδ ξ

theorem translation_integrable (b : Bool) (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (hT : 1<T) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) :
    Integrable (fun x : ℂ => TranslationWeakProfile.corrector b δ ξ x*highField D hδ ξ T S hball x) :=
  weighted_integrable D hδ ξ S hball hr (TranslationWeakProfile.corrector_continuous b hδ ξ)
    (TranslationWeakProfile.corrector_compactSupport b hδ ξ) (cutoff_subdisk hδ hT ξ _)

end PDELibNextR16.ChannelMomentsHigh
