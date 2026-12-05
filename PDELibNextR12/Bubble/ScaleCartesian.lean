import PDELibNextR12.Bubble.ScaleDomain
import PDELibNextR10.Bubble.HighHalfCartesian

/-!
# Cartesian C0 realization of the actual corrected radial scale channel

Original private PDELib R12 proofs, 2026. The actual finite inner value is used
at the physical center; it is not replaced by zero. The corrected radial Green
solution gives a genuine continuous Cartesian field, with zero outer-circle
trace and the proved physical-source norm bound on the whole closed disk.
The correction still projects the source moment, not the solution moment.
No Cartesian derivative equation, full complement inverse or nonlinear branch
is asserted here. Inherited PDELib and Mathlib provenance is retained.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PDELibNextR12.ScaleCartesian
open PDELibBubble.Jacobi
open PDELibBubble.HalfLine (weight)
open PDELibNextR7.PhysicalSourceNorm (profile)

/-- The inherited actual Green construction is continuous at every finite
log radius; no extra regularity assumption on the desired solution is used. -/
theorem solution_continuous (T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (ScaleSource.solution T g) := by
  have P := ScaleSource.project_continuous T hg
  have C : Continuous (green T (ScaleSource.project T g)) :=
    continuous_iff_continuousAt.mpr (fun t => (dgreen T t P).continuousAt)
  unfold ScaleSource.solution PDELibBubble.HalfLine.zeroTrace PDELibBubble.HalfLine.center
  exact ((C.add (ch.mul continuous_const)).sub (cz.mul continuous_const)).sub
    (continuous_const.mul cz)

/-- Polar lift using the proved, generally nonzero, finite center trace. -/
def field (δ : ℝ) (ξ : ℂ) (T : ℝ) (g : ℝ → ℝ) : ℂ → ℝ := by
  classical
  exact Function.update (fun x => ScaleSource.solution T g (Real.log (‖x-ξ‖/δ)))
    ξ (ScaleInner.innerValue T g)

@[simp] theorem field_center (δ : ℝ) (ξ : ℂ) (T : ℝ) (g : ℝ → ℝ) :
    field δ ξ T g ξ=ScaleInner.innerValue T g := by
  classical
  simp [field]

theorem field_off_center (δ : ℝ) (ξ : ℂ) (T : ℝ) (g : ℝ → ℝ)
    {x : ℂ} (hx : x≠ξ) : field δ ξ T g x=ScaleSource.solution T g (Real.log (‖x-ξ‖/δ)) := by
  classical
  simp [field,hx]

theorem continuousAt_center {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T)) :
    ContinuousAt (field δ ξ T g) ξ := by
  classical
  unfold field
  rw [continuousAt_update_same]
  exact (ScaleInner.solution_inner_limit hg hi).comp
    (PDELibNextR10.HighHalfCartesian.log_radius_limit hδ ξ)

theorem continuousAt_off_center {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) {x : ℂ} (hx : x≠ξ) :
    ContinuousAt (field δ ξ T g) x := by
  classical
  unfold field
  rw [continuousAt_update_of_ne hx]
  have hn : ‖x-ξ‖/δ≠0 := div_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)) hδ.ne'
  exact (solution_continuous T hg).continuousAt.comp
    ((by fun_prop : ContinuousAt (fun y : ℂ => ‖y-ξ‖/δ) x).log hn)

/-- The chosen extension is genuinely continuous as a Cartesian function.
Only contained-circle points are later used for physical norm and PDE claims. -/
theorem field_continuous {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T)) :
    Continuous (field δ ξ T g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=ξ
  · subst x;exact continuousAt_center hδ ξ hg hi
  · exact continuousAt_off_center hδ ξ T hg hx

/-- Actual zero trace on the physical outer circle, with no center exception. -/
theorem field_outer_trace {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T)
    (g : ℝ → ℝ) {x : ℂ} (hx : ‖x-ξ‖=δ*Real.exp T) : field δ ξ T g x=0 := by
  have hx' : x≠ξ := by
    intro H
    simp only [H,sub_self,norm_zero] at hx
    have P : 0<δ*Real.exp T := mul_pos hδ (Real.exp_pos T)
    linarith
  rw [field_off_center δ ξ T g hx',hx,
    mul_div_cancel_left₀ (Real.exp T) hδ.ne',Real.log_exp]
  exact ScaleSource.solution_trace T g
    (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (ScaleProfile.z_half hT)))

theorem innerValue_bound {T M : ℝ} (hT : 1≤T) (hM : 0≤M) {g : ℝ → ℝ}
    (hg : Continuous g) (hb : ∀t≤T, |g t|≤M*profile t) :
    |ScaleInner.innerValue T g| ≤ ScaleProfile.inverseConstant*M := by
  apply le_of_tendsto_of_tendsto
    (ScaleInner.solution_inner_limit hg (ScaleProfile.profile_integrable hM hg hb)).abs
    tendsto_const_nhds
  filter_upwards [eventually_le_atBot T] with t ht
  exact ScaleProfile.solution_profile_bound hT ht hM hg hb

/-- The physical bound includes the center, where the field uses its actual
finite radial limit. -/
theorem field_bound {δ T M : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) (hM : 0≤M)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀t≤T, |g t|≤M*profile t)
    {x : ℂ} (hx : x∈Metric.closedBall ξ (δ*Real.exp T)) :
    |field δ ξ T g x| ≤ ScaleProfile.inverseConstant*M := by
  by_cases he : x=ξ
  · subst x
    rw [field_center]
    exact innerValue_bound hT hM hg hb
  · rw [field_off_center δ ξ T g he]
    have hp : 0<‖x-ξ‖/δ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) hδ
    have H : ‖x-ξ‖≤δ*Real.exp T := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
    have ht : Real.log (‖x-ξ‖/δ)≤T :=
      (Real.log_le_iff_le_exp hp).mpr ((div_le_iff₀ hδ).mpr (by simpa only [mul_comm] using H))
    exact ScaleProfile.solution_profile_bound hT ht hM hg hb

open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 WeightedSource

/-- The actual physical mean yields a field continuous on the entire contained
closed disk, including its center and outer circle. -/
theorem physical_continuousOn_closedBall (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) :
    ContinuousOn (field δ ξ T (ScaleDomain.meanData D hδ ξ S hball))
      (Metric.closedBall ξ (δ*Real.exp T)) :=
  (field_continuous hδ ξ (ScaleDomain.mean_continuous D hδ ξ S hball)
    (ScaleProfile.profile_integrable (norm_nonneg S) (ScaleDomain.mean_continuous D hδ ξ S hball)
      (fun _t ht => ScaleDomain.mean_bound D hδ ξ S hball hr ht))).continuousOn

theorem physical_bound (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : 1≤T) {x : ℂ}
    (hx : x∈Metric.closedBall ξ (δ*Real.exp T)) :
    |field δ ξ T (ScaleDomain.meanData D hδ ξ S hball) x| ≤ ScaleProfile.inverseConstant*‖S‖ :=
  field_bound hδ ξ hT (norm_nonneg S) (ScaleDomain.mean_continuous D hδ ξ S hball)
    (fun _t ht => ScaleDomain.mean_bound D hδ ξ S hball hr ht) hx

end PDELibNextR12.ScaleCartesian
