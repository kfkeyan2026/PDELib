import PDELibNextR20.Bubble.PhysicalMomentTransport
import PDELibNextR20.Bubble.ContinuousDiskExtension
import PDELibNextR19.Bubble.ScaleUniqueness
import PDELibNextR19.Bubble.TranslationUniqueness

/-!
# Actual area moments require continuity only on the closed physical disk

Original private PDELib R20 proofs by OpenAI Codex, 2026. The exact three R16
compact annular sources vanish outside their supporting disk. A proved Tietze
extension therefore changes neither the physical products nor the relevant
Fourier coefficients. No measurability, continuity, differentiability or PDE is
assumed outside the original disk. Reuses the recorded PDELib and Mathlib
authors' results. Personal research use; no external publication or transmission.
-/
noncomputable section
open Real Set Metric MeasureTheory
namespace PDELibNextR20.LocalPhysicalMoments
open PDELibNextR16
open PDELibNextR19.ClassicalFourier
open ContinuousDiskExtension

theorem outer_bound {δ T : ℝ} (hδ : 0<δ) (hT : 1≤T) (ξ : ℂ) {x : ℂ}
    (hx : x∉closedBall ξ (δ*Real.exp T)) : δ*Real.exp 1≤‖x-ξ‖ := by
  have H : δ*Real.exp T<‖x-ξ‖ :=
    lt_of_not_ge (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx)
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hT) hδ.le).trans H.le

theorem scale_outer {δ T : ℝ} (hδ : 0<δ) (hT : 1≤T) (ξ : ℂ) {x : ℂ}
    (hx : x∉closedBall ξ (δ*Real.exp T)) : ScaleWeakData.correctionSource δ ξ x=0 := by
  simp only [ScaleWeakData.correctionSource,
    PDELibNextR10.PhysicalSupport.cutoffWeight_outer hδ (outer_bound hδ hT ξ hx),zero_mul]

theorem translation_outer (b : Bool) {δ T : ℝ} (hδ : 0<δ) (hT : 1≤T) (ξ : ℂ)
    {x : ℂ} (hx : x∉closedBall ξ (δ*Real.exp T)) :
    TranslationWeakProfile.corrector b δ ξ x=0 :=
  TranslationWeakProfile.corrector_outer b hδ ξ (outer_bound hδ hT ξ hx)

/-- A compact multiplier makes the arbitrary off-disk values irrelevant. -/
theorem weighted_extension_agrees (ξ : ℂ) (R : ℝ) {u ψ : ℂ → ℝ}
    (hu : ContinuousOn u (closedBall ξ R))
    (hψ : ∀x, x∉closedBall ξ R → ψ x=0) :
    (fun x => ψ x*u x)=(fun x => ψ x*extension ξ R u hu x) := by
  funext x
  by_cases hx : x∈closedBall ξ R
  · rw [extension_agrees ξ R u hu hx]
  · simp only [hψ x hx,zero_mul]

/-- Physical scale moments are integrable with no off-disk regularity premise. -/
theorem scale_integrable {δ T : ℝ} (hδ : 0<δ) (hT : 1≤T) (ξ : ℂ)
    {u : ℂ → ℝ} (hu : ContinuousOn u (closedBall ξ (δ*Real.exp T))) :
    Integrable (fun x => ScaleWeakData.correctionSource δ ξ x*u x) := by
  rw [weighted_extension_agrees ξ (δ*Real.exp T) hu (fun _ hx => scale_outer hδ hT ξ hx)]
  exact PhysicalMomentTransport.scale_integrable hδ ξ (extension ξ _ u hu).continuous

/-- Both translation moments are integrable under only physical disk continuity. -/
theorem translation_integrable (b : Bool) {δ T : ℝ} (hδ : 0<δ) (hT : 1≤T) (ξ : ℂ)
    {u : ℂ → ℝ} (hu : ContinuousOn u (closedBall ξ (δ*Real.exp T))) :
    Integrable (fun x => TranslationWeakProfile.corrector b δ ξ x*u x) := by
  rw [weighted_extension_agrees ξ (δ*Real.exp T) hu (fun _ hx => translation_outer b hδ hT ξ hx)]
  exact PhysicalMomentTransport.translation_integrable b hδ ξ (extension ξ _ u hu).continuous

/-- Actual scale area-to-modal transport, without any global continuity premise. -/
theorem scale_transport {δ T : ℝ} (hδ : 0<δ) (hT : 1≤T) (ξ : ℂ)
    {u : ℂ → ℝ} (hu : ContinuousOn u (closedBall ξ (δ*Real.exp T))) :
    (∫x : ℂ, ScaleWeakData.correctionSource δ ξ x*u x)=
      Real.pi*PDELibNextR13.ScaleResolvent.moment (coefficient δ ξ u true 0) := by
  rw [weighted_extension_agrees ξ (δ*Real.exp T) hu (fun _ hx => scale_outer hδ hT ξ hx)]
  rw [PhysicalMomentTransport.scale_transport hδ ξ (extension ξ _ u hu).continuous]
  congr 1
  apply PDELibNextR19.ScaleUniqueness.moment_congr
  intro t ht
  exact coefficient_agrees hδ ξ u hu true 0 (ht.2.trans hT)

/-- Both actual translation area-to-modal formulas retain the same pi factor. -/
theorem translation_transport (b : Bool) {δ T : ℝ} (hδ : 0<δ) (hT : 1≤T) (ξ : ℂ)
    {u : ℂ → ℝ} (hu : ContinuousOn u (closedBall ξ (δ*Real.exp T))) :
    (∫x : ℂ, TranslationWeakProfile.corrector b δ ξ x*u x)=
      Real.pi*PDELibNextR9.OrthogonalKernel.pairing (coefficient δ ξ u b 1) := by
  rw [weighted_extension_agrees ξ (δ*Real.exp T) hu (fun _ hx => translation_outer b hδ hT ξ hx)]
  rw [PhysicalMomentTransport.translation_transport b hδ ξ (extension ξ _ u hu).continuous]
  congr 1
  apply PDELibNextR19.TranslationUniqueness.pairing_congr
  intro t ht
  exact coefficient_agrees hδ ξ u hu b 1 (ht.2.trans hT)

theorem scale_zero_iff {δ T : ℝ} (hδ : 0<δ) (hT : 1≤T) (ξ : ℂ)
    {u : ℂ → ℝ} (hu : ContinuousOn u (closedBall ξ (δ*Real.exp T))) :
    (∫x : ℂ, ScaleWeakData.correctionSource δ ξ x*u x)=0 ↔
      PDELibNextR13.ScaleResolvent.moment (coefficient δ ξ u true 0)=0 := by
  rw [scale_transport hδ hT ξ hu,mul_eq_zero]
  simp only [Real.pi_ne_zero,false_or]

theorem translation_zero_iff (b : Bool) {δ T : ℝ} (hδ : 0<δ) (hT : 1≤T) (ξ : ℂ)
    {u : ℂ → ℝ} (hu : ContinuousOn u (closedBall ξ (δ*Real.exp T))) :
    (∫x : ℂ, TranslationWeakProfile.corrector b δ ξ x*u x)=0 ↔
      PDELibNextR9.OrthogonalKernel.pairing (coefficient δ ξ u b 1)=0 := by
  rw [translation_transport b hδ hT ξ hu,mul_eq_zero]
  simp only [Real.pi_ne_zero,false_or]

/-- The actual physical scale moments subtract, even for arbitrary off-disk values. -/
theorem scale_sub {δ T : ℝ} (hδ : 0<δ) (hT : 1≤T) (ξ : ℂ)
    {u v : ℂ → ℝ} (hu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (hv : ContinuousOn v (closedBall ξ (δ*Real.exp T))) :
    (∫x : ℂ, ScaleWeakData.correctionSource δ ξ x*(u x-v x))=
      (∫x : ℂ, ScaleWeakData.correctionSource δ ξ x*u x)-
      (∫x : ℂ, ScaleWeakData.correctionSource δ ξ x*v x) := by
  simp_rw [mul_sub]
  exact integral_sub (scale_integrable hδ hT ξ hu) (scale_integrable hδ hT ξ hv)

/-- The same subtraction statement for either actual translation direction. -/
theorem translation_sub (b : Bool) {δ T : ℝ} (hδ : 0<δ) (hT : 1≤T) (ξ : ℂ)
    {u v : ℂ → ℝ} (hu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (hv : ContinuousOn v (closedBall ξ (δ*Real.exp T))) :
    (∫x : ℂ, TranslationWeakProfile.corrector b δ ξ x*(u x-v x))=
      (∫x : ℂ, TranslationWeakProfile.corrector b δ ξ x*u x)-
      (∫x : ℂ, TranslationWeakProfile.corrector b δ ξ x*v x) := by
  simp_rw [mul_sub]
  exact integral_sub (translation_integrable b hδ hT ξ hu) (translation_integrable b hδ hT ξ hv)

end PDELibNextR20.LocalPhysicalMoments
