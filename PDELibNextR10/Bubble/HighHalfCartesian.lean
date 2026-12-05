import PDELibNextR10.Bubble.HighHalfDecay
import Mathlib.Topology.Piecewise

/-!
# Actual continuous Cartesian-center extension of the high angular series

Original private PDELib R10 proofs, 2026. Mathlib supplies the logarithmic
punctured-neighborhood limit and single-point update continuity. The angular
coordinate may be discontinuous: the previously proved inward series estimate
allows every angular path. This proves only center continuity and the circular
outer trace, not Cartesian differentiability or a full PDE reconstruction.
-/
noncomputable section
open Real Set Filter Topology
namespace PDELibNextR10.HighHalfCartesian
open PDELibNextR10.HighHalfSeries
open PDELibNextR10.HighHalfDecay

/-- The logarithmic physical radius tends inward at the actual Cartesian center. -/
theorem log_radius_limit {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    Tendsto (fun z : ℂ => Real.log (‖z-ξ‖/δ)) (𝓝[≠] ξ) atBot := by
  apply Real.tendsto_log_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have H : ContinuousAt (fun z : ℂ => ‖z-ξ‖/δ) ξ := by fun_prop
    simpa only [sub_self,norm_zero,zero_div] using H.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z≠ξ := hz
    exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz')) hδ

/-- Polar pullback of the actual high-mode sum with its proved center value. -/
def field (δ : ℝ) (ξ : ℂ) (T : ℝ) (g angular : ℕ → ℝ → ℝ) : ℂ → ℝ := by
  classical
  exact Function.update
    (fun z : ℂ => series T g angular (Real.log (‖z-ξ‖/δ),Complex.arg (z-ξ))) ξ 0

@[simp] theorem field_center (δ : ℝ) (ξ : ℂ) (T : ℝ) (g angular : ℕ → ℝ → ℝ) :
    field δ ξ T g angular ξ=0 := by
  classical
  simp [field]

theorem field_off_center (δ : ℝ) (ξ : ℂ) (T : ℝ) (g angular : ℕ → ℝ → ℝ)
    {z : ℂ} (hz : z≠ξ) :
    field δ ξ T g angular z=
      series T g angular (Real.log (‖z-ξ‖/δ),Complex.arg (z-ξ)) := by
  classical
  simp [field,hz]

/-- Genuine Cartesian C0 extension at the center, for sources decaying inward. -/
theorem continuousAt_center {δ T M : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {g angular : ℕ → ℝ → ℝ} (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t≤T → |g k t|≤M) (ha : ∀ k θ, |angular k θ|≤1)
    (hg0 : ∀ k, Tendsto (g k) atBot (𝓝 0)) :
    ContinuousAt (field δ ξ T g angular) ξ := by
  classical
  unfold field
  rw [continuousAt_update_same]
  exact series_inner_limit hM hg hb ha hg0 (log_radius_limit hδ ξ)
    (fun z : ℂ => Complex.arg (z-ξ))

/-- The constructed field has exact zero outer trace on the physical circle. -/
theorem field_outer_trace {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (g angular : ℕ → ℝ → ℝ)
    {z : ℂ} (hz : ‖z-ξ‖=δ*Real.exp T) : field δ ξ T g angular z=0 := by
  have hz' : z≠ξ := by
    intro h
    simp only [h,sub_self,norm_zero] at hz
    have H : 0<δ*Real.exp T := mul_pos hδ (Real.exp_pos T)
    linarith
  rw [field_off_center δ ξ T g angular hz',hz,
    mul_div_cancel_left₀ (Real.exp T) hδ.ne',Real.log_exp]
  exact outer_trace T g angular (Complex.arg (z-ξ))

open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 WeightedSource
open PDELibNextR9.LocalHighMode (coefficients coefficients_continuous coefficient_bound)

/-- Actual domain-source high series extend continuously to the actual moving
bubble center. No source decay hypothesis is left to the caller. -/
theorem physical_center_continuity (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {angular : ℕ → ℝ → ℝ}
    (hac : ∀ k, Continuous (angular k)) (ha : ∀ k θ, |angular k θ|≤1) :
    ContinuousAt (field δ ξ T (coefficients D hδ ξ S hball angular) angular) ξ :=
  continuousAt_center hδ ξ (by positivity : 0≤2*‖S‖)
    (coefficients_continuous D hδ ξ S hball hac)
    (fun k t ht => coefficient_bound D hδ ξ S hball hr ht (angular k) (fun θ _ => ha k θ)) ha
    (physical_coefficient_limit D hδ ξ S hball hr ha)

end PDELibNextR10.HighHalfCartesian
