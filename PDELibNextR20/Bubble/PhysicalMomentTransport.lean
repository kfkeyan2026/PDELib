import PDELibNextR20.Bubble.PhysicalMomentBase
import PDELibNextR16.Bubble.ScaleWeakData
import PDELibNextR16.Bubble.TranslationWeakProfile
import PDELibNextR13.Bubble.ScaleResolvent

/-!
# Three actual physical moments equal the actual modal moments

Original private PDELib R20 proofs by OpenAI Codex, 2026. The exact R16
Cartesian correction sources are retained. R13 polar/Fubini and the R20
arbitrary-function transport yield the identities for every continuous physical
function, with the exact pi normalization. Each area product is integrable;
no separated-variable or zero-moment representation is assumed. Inherited
PDELib and Mathlib authorship and notices are retained. Personal research use
only; no external publication or transmission.
-/
noncomputable section
open Real Set MeasureTheory Metric
namespace PDELibNextR20.PhysicalMomentTransport
open PDELibNextR13.PolarDifferential
open PDELibNextR19.ClassicalFourier
open PDELibNextR19.ClassicalFourierCalculus (trig)
open PDELibNextR16

/-- The genuine radial correction has compact annular support. -/
theorem scale_compactSupport {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    HasCompactSupport (ScaleWeakData.correctionSource δ ξ) := by
  apply HasCompactSupport.intro (isCompact_closedBall ξ (δ*Real.exp 1))
  intro x hx
  have H : δ*Real.exp 1≤‖x-ξ‖ :=
    (lt_of_not_ge (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx)).le
  simp only [ScaleWeakData.correctionSource,
    PDELibNextR10.PhysicalSupport.cutoffWeight_outer hδ H,zero_mul]

/-- The actual scale area moment is genuinely integrable for any continuous u. -/
theorem scale_integrable {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) : Integrable (fun x => ScaleWeakData.correctionSource δ ξ x*u x) :=
  PhysicalMomentBase.product_integrable (ScaleWeakData.correctionSource_continuous hδ ξ)
    (scale_compactSupport hδ ξ) hu

/-- Actual physical area moment equals pi times the scale moment of the real
1/pi Fourier coefficient. That zero-frequency coefficient is twice the mean. -/
theorem scale_transport {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) :
    (∫x : ℂ, ScaleWeakData.correctionSource δ ξ x*u x)=
      Real.pi*PDELibNextR13.ScaleResolvent.moment (coefficient δ ξ u true 0) := by
  have H := PhysicalMomentBase.transport hδ ξ
    (ScaleWeakData.correctionSource_continuous hδ ξ) (scale_compactSupport hδ ξ) hu
    PDELibNextR12.ScaleSource.source_continuous (k:=fun _ => (1:ℝ)) continuous_const
    (fun _ => rfl) (fun _ ht => PDELibNextR12.ScaleSource.source_zero ht)
    (fun t θ => by simpa only [mul_one] using ScaleWeakData.correctionSource_pullback hδ ξ t θ)
  change (∫x : ℂ, ScaleWeakData.correctionSource δ ξ x*u x)=
    Real.pi*PDELibBubble.Jacobi.prim (-1) (fun t => PDELibNextR12.ScaleSource.source t*
      PDELibNextR19.ClassicalFourierCalculus.average (pullback δ ξ u) (trig true 0) t) 1
  have E : trig true 0=(fun _ => (1:ℝ)) := by funext θ;simp [trig]
  rw [E]
  exact H

/-- Both genuine translation moment products are integrable. -/
theorem translation_integrable (b : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) : Integrable (fun x => TranslationWeakProfile.corrector b δ ξ x*u x) :=
  PhysicalMomentBase.product_integrable (TranslationWeakProfile.corrector_continuous b hδ ξ)
    (TranslationWeakProfile.corrector_compactSupport b hδ ξ) hu

/-- Both physical translation moments use the same pi normalization. -/
theorem translation_transport (b : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) :
    (∫x : ℂ, TranslationWeakProfile.corrector b δ ξ x*u x)=
      Real.pi*PDELibNextR9.OrthogonalKernel.pairing (coefficient δ ξ u b 1) := by
  have hk : Continuous (trig b 1) :=
    (PDELibNextR19.ClassicalFourierCalculus.trig_contDiff b 1 (m:=0)).continuous
  have hp : Function.Periodic (trig b 1) (2*Real.pi) := by
    intro θ
    cases b <;> simp [trig,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have H := PhysicalMomentBase.transport hδ ξ
    (TranslationWeakProfile.corrector_continuous b hδ ξ)
    (TranslationWeakProfile.corrector_compactSupport b hδ ξ) hu
    PDELibNextR7.TranslationCutoff.source_continuous hk hp
    (fun _ ht => PDELibNextR7.TranslationCutoff.source_zero ht)
    (fun t θ => by
      simpa only [PDELibNextR11.HighWeakTensor.angular,trig,Nat.cast_one] using
        TranslationWeakProfile.corrector_pullback b hδ ξ t θ)
  change (∫x : ℂ, TranslationWeakProfile.corrector b δ ξ x*u x)=
    Real.pi*PDELibBubble.Jacobi.prim (-1) (fun t => PDELibNextR7.TranslationCutoff.source t*
      PDELibNextR19.ClassicalFourierCalculus.average (pullback δ ξ u) (trig b 1) t) 1
  exact H

/-- The true area-zero constraint is equivalent to the scale modal constraint. -/
theorem scale_zero_iff {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ} (hu : Continuous u) :
    (∫x : ℂ, ScaleWeakData.correctionSource δ ξ x*u x)=0 ↔
      PDELibNextR13.ScaleResolvent.moment (coefficient δ ξ u true 0)=0 := by
  rw [scale_transport hδ ξ hu,mul_eq_zero]
  simp only [Real.pi_ne_zero,false_or]

/-- Each true translation area-zero constraint equals its actual modal constraint. -/
theorem translation_zero_iff (b : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) :
    (∫x : ℂ, TranslationWeakProfile.corrector b δ ξ x*u x)=0 ↔
      PDELibNextR9.OrthogonalKernel.pairing (coefficient δ ξ u b 1)=0 := by
  rw [translation_transport b hδ ξ hu,mul_eq_zero]
  simp only [Real.pi_ne_zero,false_or]

end PDELibNextR20.PhysicalMomentTransport
