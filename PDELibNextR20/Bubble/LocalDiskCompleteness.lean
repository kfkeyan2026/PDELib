import PDELibNextR20.Bubble.ContinuousDiskExtension
import PDELibNextR19.Bubble.ClassicalFourierCompleteness
import PDELibNextR19.Bubble.ClassicalDiskGeometry

/-!
# Actual Fourier completeness for functions continuous only on the closed disk

Original private PDELib R20 proof by OpenAI Codex, 2026. The constructed
Tietze representative is used only where it equals the original function.
The inherited actual L² Fourier completeness and centre-continuity argument
then recover every point of the physical disk. All inherited PDELib and
Mathlib authorship retained. Private research use; no external publication.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR20.LocalDiskUniqueness

/-- Actual vanishing profile coefficients determine a disk-continuous function,
including its centre, without any assumption on values outside the disk. -/
theorem zero_of_coefficients {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (hc : ∀b n t, t≤T → PDELibNextR19.ClassicalFourier.coefficient δ ξ u b n t=0) :
    ∀x∈closedBall ξ (δ*Real.exp T), u x=0 := by
  let v := ContinuousDiskExtension.extension ξ (δ*Real.exp T) u hu
  have E (b : Bool) (n : ℕ) (t : ℝ) (ht : t≤T) :
      PDELibNextR19.ClassicalFourier.coefficient δ ξ v b n t=0 := by
    rw [show PDELibNextR19.ClassicalFourier.coefficient δ ξ v b n t=
      PDELibNextR19.ClassicalFourier.coefficient δ ξ u b n t from
        ContinuousDiskExtension.coefficient_agrees hδ ξ u hu b n ht]
    exact hc b n t ht
  have V0 : ∀x∈closedBall ξ (δ*Real.exp T), v x=0 := by
    apply PDELibNextR19.ClassicalDiskGeometry.vanish_on_disk hδ ξ v.continuous.continuousAt
    intro t ht θ
    have C := PDELibNextR19.ClassicalFourierCompleteness.circle_zero hδ ξ v.continuous t
      (fun b n => E b n t ht) θ
    simpa only [PDELibNextR13.PolarDifferential.point_eq_circlePoint] using C
  intro x hx
  rw [←ContinuousDiskExtension.extension_agrees ξ (δ*Real.exp T) u hu hx]
  exact V0 x hx

end PDELibNextR20.LocalDiskUniqueness
