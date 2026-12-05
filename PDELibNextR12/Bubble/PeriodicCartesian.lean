import PDELibNextR12.Bubble.PeriodicModes
import PDELibNextR10.Bubble.HighHalfCartesian

/-!
# Continuous Cartesian high inverse across the angular branch cut

Original private PDELib R12 proofs, 2026. The same R10 Cartesian field is
identified with its angular-quotient representative off the bubble center.
Mathlib's continuous complex argument modulo 2*pi handles both sides of the
negative real ray. The already proved inward decay supplies the center value.
The result is genuine C0 continuity on the full contained closed disk, not C2
regularity, weak removal of the center, or a general-domain boundary inverse.
Preserve inherited PDELib and Mathlib author/source and private-use notices.
-/
noncomputable section
open Real Set Filter Topology
namespace PDELibNextR12.PeriodicCartesian
open PDELibNextR12.PeriodicModes
open PDELibNextR11.HighWeakTensor
open PDELibNextR10.HighHalfSeries
open PDELibNextR10.HighHalfCartesian
open PDELibNextR10.HighHalfDecay

/-- Log radius together with a genuine circle-valued angle. -/
def coordinates (δ : ℝ) (ξ z : ℂ) : ℝ × Real.Angle :=
  (Real.log (‖z-ξ‖/δ),(Complex.arg (z-ξ) : Real.Angle))

/-- No slit-plane restriction is required for the circle-valued coordinates. -/
theorem coordinates_continuousAt {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {z : ℂ} (hz : z≠ξ) :
    ContinuousAt (coordinates δ ξ) z := by
  have hn : ‖z-ξ‖/δ≠0 := div_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)) hδ.ne'
  have hr : ContinuousAt (fun w : ℂ => Real.log (‖w-ξ‖/δ)) z :=
    (by fun_prop : ContinuousAt (fun w : ℂ => ‖w-ξ‖/δ) z).log hn
  have ha : ContinuousAt (fun w : ℂ => (Complex.arg (w-ξ) : Real.Angle)) z :=
    (Complex.continuousAt_arg_coe_angle (sub_ne_zero.mpr hz)).comp (x:=z)
      (f:=fun w : ℂ => w-ξ) (g:=Real.Angle.coe ∘ Complex.arg)
      (by fun_prop : ContinuousAt (fun w : ℂ => w-ξ) z)
  exact hr.prodMk ha

/-- Physical closed-disk points off the center land in the entire inward
quotient cylinder, including its outer boundary. -/
theorem coordinates_mapsTo {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    MapsTo (coordinates δ ξ) (Metric.closedBall ξ (δ*Real.exp T) \ {ξ}) (circleCylinder T) := by
  intro z hz
  have hz0 : z≠ξ := by simpa only [mem_singleton_iff] using hz.2
  have hp : 0<‖z-ξ‖/δ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz0)) hδ
  have hb : ‖z-ξ‖≤δ*Real.exp T := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hz.1
  exact (Real.log_le_iff_le_exp hp).mpr ((div_le_iff₀ hδ).mpr (by simpa only [mul_comm] using hb))

/-- Exact identification with the existing actual Green field. -/
theorem field_eq_circle (b : Bool) (δ T : ℝ) (ξ : ℂ) (g : ℕ → ℝ → ℝ)
    {z : ℂ} (hz : z≠ξ) :
    field δ ξ T g (angularFamily b) z=circleSeries b T g (coordinates δ ξ z) := by
  rw [field_off_center δ ξ T g (angularFamily b) hz]
  exact (circleSeries_coe b T _ _ g).symm

/-- The actual field is continuous throughout the punctured closed disk,
including the branch cut where principal arg itself is discontinuous. -/
theorem field_continuousOn_punctured (b : Bool) {δ T M : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {g : ℕ → ℝ → ℝ} (hM : 0≤M) (hg : ∀k, Continuous (g k))
    (hb : ∀k t, t≤T → |g k t|≤M) :
    ContinuousOn (field δ ξ T g (angularFamily b)) (Metric.closedBall ξ (δ*Real.exp T) \ {ξ}) := by
  have hc : ContinuousOn (coordinates δ ξ) (Metric.closedBall ξ (δ*Real.exp T) \ {ξ}) := by
    intro z hz
    exact (coordinates_continuousAt hδ ξ (by simpa only [mem_singleton_iff] using hz.2)).continuousWithinAt
  apply ((circleSeries_continuousOn b hM hg hb).comp hc (coordinates_mapsTo hδ ξ)).congr
  intro z hz
  exact field_eq_circle b δ T ξ g (by simpa only [mem_singleton_iff] using hz.2)

/-- Inner source decay closes the center as well; this is actual continuity on
the full physical closed disk, not only continuity at its distinguished center. -/
theorem field_continuousOn_closedBall (b : Bool) {δ T M : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {g : ℕ → ℝ → ℝ} (hM : 0≤M) (hg : ∀k, Continuous (g k))
    (hb : ∀k t, t≤T → |g k t|≤M) (hg0 : ∀k, Tendsto (g k) atBot (𝓝 0)) :
    ContinuousOn (field δ ξ T g (angularFamily b)) (Metric.closedBall ξ (δ*Real.exp T)) := by
  intro z hz
  by_cases he : z=ξ
  · subst z
    exact (continuousAt_center hδ ξ hM hg hb
      (fun k θ => angular_bound b ((k:ℝ)+2) θ) hg0).continuousWithinAt
  · apply continuousWithinAt_sdiff_singleton.mp
    exact field_continuousOn_punctured b hδ ξ hM hg hb z ⟨hz,by simpa only [mem_singleton_iff] using he⟩

open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 WeightedSource
open PDELibNextR9.LocalHighMode (coefficients coefficients_continuous coefficient_bound)

/-- The same original domain source yields a genuinely continuous Cartesian
high field on the entire contained closed disk. All decay is proved already
for that source and is not left as an additional hypothesis. -/
theorem physical_continuousOn_closedBall (b : Bool) (D : Domain) {δ r T : ℝ}
    (hδ : 0<δ) (ξ : ℂ) (S : WeightedSource.Space D)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r) :
    ContinuousOn (field δ ξ T (coefficients D hδ ξ S hball (angularFamily b)) (angularFamily b))
      (Metric.closedBall ξ (δ*Real.exp T)) :=
  field_continuousOn_closedBall b hδ ξ (by positivity : 0≤2*‖S‖)
    (coefficients_continuous D hδ ξ S hball
      (fun k => (angular_contDiff b ((k:ℝ)+2)).continuous))
    (fun k t ht => coefficient_bound D hδ ξ S hball hr ht (angularFamily b k)
      (fun θ _ => angular_bound b ((k:ℝ)+2) θ))
    (physical_coefficient_limit D hδ ξ S hball hr
      (fun k θ => angular_bound b ((k:ℝ)+2) θ))

/-- Genuine interior Cartesian continuity at every point, including both the
angular branch ray and the physical center. -/
theorem physical_continuousAt (b : Bool) (D : Domain) {δ r T : ℝ}
    (hδ : 0<δ) (ξ : ℂ) (S : WeightedSource.Space D)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    {z : ℂ} (hz : z∈Metric.ball ξ (δ*Real.exp T)) :
    ContinuousAt (field δ ξ T (coefficients D hδ ξ S hball (angularFamily b)) (angularFamily b)) z :=
  ((physical_continuousOn_closedBall b D hδ ξ S hball hr).mono Metric.ball_subset_closedBall).continuousAt
    (Metric.isOpen_ball.mem_nhds hz)

/-- Both actual component families assemble as one continuous high field. -/
theorem physical_both_continuousOn (D : Domain) {δ r T : ℝ}
    (hδ : 0<δ) (ξ : ℂ) (S : WeightedSource.Space D)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r) :
    ContinuousOn (fun z =>
      field δ ξ T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) z+
      field δ ξ T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) z)
      (Metric.closedBall ξ (δ*Real.exp T)) :=
  (physical_continuousOn_closedBall true D hδ ξ S hball hr).add
    (physical_continuousOn_closedBall false D hδ ξ S hball hr)

end PDELibNextR12.PeriodicCartesian
