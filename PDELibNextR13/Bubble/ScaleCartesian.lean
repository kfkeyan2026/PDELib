import PDELibNextR13.Bubble.ScaleDomain
import PDELibNextR10.Bubble.HighHalfCartesian

/-!
# Physical continuous realization of the solution-orthogonal scale inverse

Private PDELib R13 adaptation of the attributed R12 ScaleCartesian proofs.
The same log-radius and Function.update construction is reused with the new
actual solution-orthogonal inverse and its actual finite inner value. Neither
a fictitious zero center value nor a general-domain boundary claim is used.
The original mean of the physical WeightedSource supplies the concrete client.
All inherited authors and private-use restrictions remain applicable.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PDELibNextR13.ScaleCartesian
open PDELibBubble.HalfLine (weight total)
open ScaleResolvent (threshold)

/-- Physical lift using the actual finite center value of the corrected inverse. -/
def field (δ : ℝ) (ξ : ℂ) (T : ℝ) (g : ℝ → ℝ) : ℂ → ℝ := by
  classical
  exact Function.update (fun x => ScaleOrthogonal.solution T g (Real.log (‖x-ξ‖/δ)))
    ξ (ScaleOrthogonal.innerValue T g)

@[simp] theorem field_center (δ : ℝ) (ξ : ℂ) (T : ℝ) (g : ℝ → ℝ) :
    field δ ξ T g ξ=ScaleOrthogonal.innerValue T g := by
  classical
  simp [field]

theorem field_off_center (δ : ℝ) (ξ : ℂ) (T : ℝ) (g : ℝ → ℝ)
    {x : ℂ} (hx : x≠ξ) :
    field δ ξ T g x=ScaleOrthogonal.solution T g (Real.log (‖x-ξ‖/δ)) := by
  classical
  simp [field,hx]

theorem continuousAt_center {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T)) :
    ContinuousAt (field δ ξ T g) ξ := by
  classical
  unfold field
  rw [continuousAt_update_same]
  exact (ScaleOrthogonal.solution_inner_limit hg hi).comp
    (PDELibNextR10.HighHalfCartesian.log_radius_limit hδ ξ)

theorem continuousAt_off_center {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) {x : ℂ} (hx : x≠ξ) :
    ContinuousAt (field δ ξ T g) x := by
  classical
  unfold field
  rw [continuousAt_update_of_ne hx]
  have hn : ‖x-ξ‖/δ≠0 := div_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)) hδ.ne'
  exact (ScaleOrthogonal.solution_continuous T hg).continuousAt.comp
    ((by fun_prop : ContinuousAt (fun y : ℂ => ‖y-ξ‖/δ) x).log hn)

/-- Global C0 of the chosen extension. PDE source claims still use contained circles. -/
theorem field_continuous {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T)) :
    Continuous (field δ ξ T g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=ξ
  · subst x;exact continuousAt_center hδ ξ hg hi
  · exact continuousAt_off_center hδ ξ T hg hx

theorem field_outer_trace {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : threshold≤T)
    (g : ℝ → ℝ) {x : ℂ} (hx : ‖x-ξ‖=δ*Real.exp T) : field δ ξ T g x=0 := by
  have hx' : x≠ξ := by
    intro H
    simp only [H,sub_self,norm_zero] at hx
    have P : 0<δ*Real.exp T := mul_pos hδ (Real.exp_pos T)
    linarith
  rw [field_off_center δ ξ T g hx',hx,
    mul_div_cancel_left₀ (Real.exp T) hδ.ne',Real.log_exp]
  exact ScaleOrthogonal.solution_trace hT g

/-- The bound includes the physical center and uses the actual source moment norm. -/
theorem field_bound {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : threshold≤T)
    {g : ℝ → ℝ} (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T))
    {x : ℂ} (hx : x∈Metric.closedBall ξ (δ*Real.exp T)) :
    |field δ ξ T g x|≤ScaleUniform.inverseConstant*total T (weight g) := by
  by_cases he : x=ξ
  · subst x
    rw [field_center]
    exact ScaleUniform.innerValue_bound hT hg hi
  · rw [field_off_center δ ξ T g he]
    have hp : 0<‖x-ξ‖/δ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) hδ
    have H : ‖x-ξ‖≤δ*Real.exp T := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
    have ht : Real.log (‖x-ξ‖/δ)≤T :=
      (Real.log_le_iff_le_exp hp).mpr ((div_le_iff₀ hδ).mpr (by simpa only [mul_comm] using H))
    exact ScaleUniform.solution_bound hT ht hg hi

/-- The annular physical pairing sees precisely the continuous center-corrected field. -/
theorem field_density_eq (δ : ℝ) (ξ : ℂ) (T : ℝ) (g : ℝ → ℝ) (x : ℂ) :
    PDELibNextR12.PhysicalScaleMoments.density δ (ScaleOrthogonal.solution T g) (x-ξ)=
      PDELibNextR10.PhysicalOrthogonality.cutoffWeight δ (x-ξ)*
      PDELibNextR12.PhysicalScale.mode δ (x-ξ)*field δ ξ T g x := by
  by_cases hx : x=ξ
  · subst x
    simp [PDELibNextR12.PhysicalScaleMoments.density,
      PDELibNextR10.PhysicalOrthogonality.cutoffWeight]
  · unfold PDELibNextR12.PhysicalScaleMoments.density
    rw [field_off_center δ ξ T g hx]
    rfl

theorem field_moment_integrable {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x : ℂ => PDELibNextR10.PhysicalOrthogonality.cutoffWeight δ (x-ξ)*
      PDELibNextR12.PhysicalScale.mode δ (x-ξ)*field δ ξ T g x) := by
  simp_rw [←field_density_eq δ ξ T g]
  simpa only [sub_eq_add_neg] using
    (PDELibNextR12.PhysicalScaleMoments.density_integrable hδ
      (ScaleOrthogonal.solution_continuous T hg)).comp_add_right (-ξ)

/-- A genuine planar zero moment of the actual continuous field, not merely its radial encoding. -/
theorem field_area_orthogonal {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : threshold≤T)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫x : ℂ, PDELibNextR10.PhysicalOrthogonality.cutoffWeight δ (x-ξ)*
      PDELibNextR12.PhysicalScale.mode δ (x-ξ)*field δ ξ T g x)=0 := by
  simp_rw [←field_density_eq δ ξ T g]
  rw [integral_sub_right_eq_self,PDELibNextR12.PhysicalScaleMoments.area_pairing hδ]
  have H := ScaleOrthogonal.solution_orthogonal hT hg
  change PDELibNextR12.PhysicalScaleMoments.pairing (ScaleOrthogonal.solution T g)=0 at H
  rw [H,mul_zero]

open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 WeightedSource
open PDELibNextR12.ScaleDomain (meanData mean_continuous)

/-- Same original domain source, with actual center value and no seam. -/
theorem physical_continuousOn_closedBall (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) :
    ContinuousOn (field δ ξ T (meanData D hδ ξ S hball))
      (Metric.closedBall ξ (δ*Real.exp T)) :=
  (field_continuous hδ ξ (mean_continuous D hδ ξ S hball)
    (ScaleDomain.mean_integrable D hδ ξ S hball hr)).continuousOn

theorem physical_bound (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) {x : ℂ}
    (hx : x∈Metric.closedBall ξ (δ*Real.exp T)) :
    |field δ ξ T (meanData D hδ ξ S hball) x|≤(5*ScaleUniform.inverseConstant)*‖S‖ := by
  have A := field_bound hδ ξ hT (mean_continuous D hδ ξ S hball)
    (ScaleDomain.mean_integrable D hδ ξ S hball hr) hx
  have B := mul_le_mul_of_nonneg_left (ScaleDomain.mean_total_bound D hδ ξ S hball hr hT)
    ScaleUniform.inverseConstant_pos.le
  exact A.trans (B.trans_eq (by ring))

end PDELibNextR13.ScaleCartesian
