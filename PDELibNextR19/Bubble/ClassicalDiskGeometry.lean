import PDELibNextR8.Bubble.FourierSource
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Passing from all actual inner circles to the whole closed disk

Original private PDELib R19 proofs by OpenAI Codex, 2026. Mathlib authors are
thanked for the complex polar representation and real logarithm. Reuses the
actual R8 physical circle map. The centre is recovered by continuity, not by
an assumed puncture-removal identity. Private research use; no publication.
-/
noncomputable section
open Real Set Metric Filter Topology
namespace PDELibNextR19.ClassicalDiskGeometry
open PDELibNextR8.FourierSource

/-- Every noncentral point in the closed disk is on an admissible actual circle. -/
theorem circle_representation {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {z : ℂ}
    (hz : z∈closedBall ξ (δ*Real.exp T)) (hne : z≠ξ) :
    ∃ t≤T, ∃θ, circlePoint δ ξ t θ=z := by
  have hp : 0<‖z-ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let t := Real.log (‖z-ξ‖/δ)
  have ht : t≤T := by
    apply (Real.log_le_iff_le_exp (div_pos hp hδ)).mpr
    apply (div_le_iff₀ hδ).mpr
    have H := Metric.mem_closedBall.mp hz
    rw [dist_eq_norm] at H
    nlinarith
  refine ⟨t,ht,(z-ξ).arg,?_⟩
  have R : δ*Real.exp t=‖z-ξ‖ := by
    dsimp [t]
    rw [Real.exp_log (div_pos hp hδ)]
    field_simp
  unfold circlePoint
  rw [←mul_assoc,←Complex.ofReal_mul,R,Complex.norm_mul_exp_arg_mul_I]
  ring

/-- The physical circle tends to its actual centre at the inward endpoint. -/
theorem circle_inward (δ : ℝ) (ξ : ℂ) :
    Tendsto (fun t => circlePoint δ ξ t 0) atBot (𝓝 ξ) := by
  have E : Tendsto (fun t : ℝ => (Real.exp t:ℂ)) atBot (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot
  simpa [circlePoint] using tendsto_const_nhds.add (E.const_mul (δ:ℂ))

/-- Vanishing on every actual inner circle and continuity also give the centre. -/
theorem vanish_on_disk {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : ContinuousAt u ξ)
    (hc : ∀t≤T, ∀θ, u (circlePoint δ ξ t θ)=0) :
    ∀z∈closedBall ξ (δ*Real.exp T), u z=0 := by
  have C : u ξ=0 := by
    apply tendsto_nhds_unique (hu.tendsto.comp (circle_inward δ ξ))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot T] with t ht
    exact (hc t ht 0).symm
  intro z hz
  by_cases he : z=ξ
  · simpa only [he] using C
  · obtain ⟨t,ht,θ,H⟩ := circle_representation hδ ξ hz he
    rw [←H]
    exact hc t ht θ

end PDELibNextR19.ClassicalDiskGeometry
