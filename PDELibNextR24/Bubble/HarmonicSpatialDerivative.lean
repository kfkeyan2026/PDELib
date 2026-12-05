import PDELibNextR23.Bubble.HarmonicCenterC2
import PDELibNextR7.Bubble.ProjectionResidualBounds

/-!
# Bounded actual spatial derivative evaluation for Perron extensions

Original private PDELib R24 proofs by OpenAI Codex /spatial_r24.
The derivative bound is deduced from the accepted R7 Poisson-kernel oscillation
estimate and genuine harmonic differentiability. The Perron solution operator
and its maximum principle are inherited R4/R8 constructions. No gradient bound,
spatial inverse, or regularity theorem is supplied as an extra hypothesis.
The maps act on true continuous boundary/closure data with their usual norms.
Retain the inherited authorship, dependency notices, and personal research use.
-/
noncomputable section
open Set Metric Real Filter Topology InnerProductSpace
namespace PDELibNextR24.HarmonicSpatialDerivative
open PDELibNextR7.MovingProjection
open PDELibNextR8 HarmonicLift HarmonicCenter

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup C(frontier D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(frontier D.region,ℝ) := inferInstance

/-- The genuine derivative bound obtained from the actual Poisson oscillation. -/
theorem harmonic_fderiv_norm {f : ℂ → ℝ} {z : ℂ} {r M : ℝ}
    (hr : 0<r) (hM : 0≤M) (hf : HarmonicContOnCl f (ball z r))
    (hb : ∀x∈sphere z r, |f x|≤M) :
    ‖fderiv ℝ f z‖≤4*M/r := by
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [ball_mem_nhds z (half_pos hr)] with x hx
  rw [Real.norm_eq_abs]
  exact harmonic_near_center hr hf hb ((mem_ball_iff_norm.mp hx).le)

/-- The actual ambient Perron extension of continuous boundary data. -/
def field (D : Domain) (g : C(frontier D.region,ℝ)) : ℂ → ℝ :=
  lift D (boundaryData D g)

theorem field_harmonic (D : Domain) (g : C(frontier D.region,ℝ)) :
    HarmonicContOnCl (field D g) D.region :=
  (lift_spec D (boundaryData_continuous D g)).1

theorem field_differentiable (D : Domain) {z : ℂ} (hz : z∈D.region)
    (g : C(frontier D.region,ℝ)) : DifferentiableAt ℝ (field D g) z :=
  ((field_harmonic D g).1 z hz).1.differentiableAt (by norm_num)

theorem field_fderiv_add (D : Domain) {z : ℂ} (hz : z∈D.region)
    (g h : C(frontier D.region,ℝ)) :
    fderiv ℝ (field D (g+h)) z=fderiv ℝ (field D g) z+fderiv ℝ (field D h) z := by
  have H : field D (g+h) =ᶠ[𝓝 z] fun x => field D g x+field D h x := by
    filter_upwards [D.isOpen.mem_nhds hz] with x hx
    exact congrArg (fun F : C(closure D.region,ℝ) => F ⟨x,subset_closure hx⟩)
      (extend_add D g h)
  exact H.fderiv_eq.trans (fderiv_fun_add (field_differentiable D hz g)
    (field_differentiable D hz h))

theorem field_fderiv_smul (D : Domain) {z : ℂ} (hz : z∈D.region)
    (c : ℝ) (g : C(frontier D.region,ℝ)) :
    fderiv ℝ (field D (c • g)) z=c • fderiv ℝ (field D g) z := by
  have H : field D (c • g) =ᶠ[𝓝 z] c • field D g := by
    filter_upwards [D.isOpen.mem_nhds hz] with x hx
    exact congrArg (fun F : C(closure D.region,ℝ) => F ⟨x,subset_closure hx⟩)
      (extend_smul D c g)
  exact H.fderiv_eq.trans (fderiv_const_smul (field_differentiable D hz g) c)

theorem field_fderiv_norm (D : Domain) {z : ℂ} {r : ℝ} (hr : 0<r)
    (hball : closedBall z r⊆D.region) (g : C(frontier D.region,ℝ)) :
    ‖fderiv ℝ (field D g) z‖≤(4/r)*‖g‖ := by
  have H := harmonic_fderiv_norm hr (norm_nonneg g)
    ((field_harmonic D g).mono (ball_subset_closedBall.trans hball))
    (fun x hx => show |field D g x|≤‖g‖ from
      (show ‖extend D g ⟨x,subset_closure (hball (sphere_subset_closedBall hx))⟩‖≤‖g‖ from
        (ContinuousMap.norm_coe_le_norm _ _).trans (norm_extend_le D g)))
  convert H using 1; ring

/-- Spatial derivative evaluation of the constructed Perron solution. -/
def boundaryGradient (D : Domain) {z : ℂ} {r : ℝ} (hr : 0<r)
    (hball : closedBall z r⊆D.region) :
    C(frontier D.region,ℝ) →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g => fderiv ℝ (field D g) z
      map_add' := field_fderiv_add D (hball (mem_closedBall_self hr.le))
      map_smul' := field_fderiv_smul D (hball (mem_closedBall_self hr.le)) }
    (4/r) (field_fderiv_norm D hr hball)

@[simp] theorem boundaryGradient_apply (D : Domain) {z : ℂ} {r : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region) (g : C(frontier D.region,ℝ)) :
    boundaryGradient D hr hball g=fderiv ℝ (field D g) z := rfl

theorem norm_boundaryGradient_le (D : Domain) {z : ℂ} {r : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region) :
    ‖boundaryGradient D hr hball‖≤4/r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact field_fderiv_norm D hr hball

/-- The ordinary restriction to the boundary, with the inherited uniform norm. -/
def boundaryTrace (D : Domain) : C(closure D.region,ℝ) →L[ℝ] C(frontier D.region,ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun F => ⟨fun x => F ⟨x,frontier_subset_closure x.property⟩,
        F.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    1 (fun F => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg F)).mpr
        (fun x => F.norm_coe_le_norm ⟨x,frontier_subset_closure x.property⟩))

@[simp] theorem boundaryTrace_apply (D : Domain) (F : C(closure D.region,ℝ))
    (x : frontier D.region) : boundaryTrace D F x=F ⟨x,frontier_subset_closure x.property⟩ := rfl

theorem norm_boundaryTrace_le (D : Domain) : ‖boundaryTrace D‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro F
  rw [one_mul]
  exact (ContinuousMap.norm_le _ (norm_nonneg F)).mpr
    (fun x => F.norm_coe_le_norm ⟨x,frontier_subset_closure x.property⟩)

/-- Differentiate the actual Perron extension of the trace of a closure datum.
For a harmonic closure datum this is its true spatial derivative. -/
def gradient (D : Domain) {z : ℂ} {r : ℝ} (hr : 0<r)
    (hball : closedBall z r⊆D.region) :
    C(closure D.region,ℝ) →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (boundaryGradient D hr hball).comp (boundaryTrace D)

theorem norm_gradient_le (D : Domain) {z : ℂ} {r : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region) : ‖gradient D hr hball‖≤4/r := by
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  have H := mul_le_mul (norm_boundaryGradient_le D hr hball)
    (norm_boundaryTrace_le D) (norm_nonneg (boundaryTrace D)) (by positivity : 0≤4/r)
  simpa only [mul_one] using H

/-- The extension is not a surrogate on harmonic data: it has the same germ. -/
theorem gradient_eq_of_harmonic (D : Domain) {z : ℂ} {r : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region)
    {f : ℂ → ℝ} (hf : HarmonicContOnCl f D.region) (F : C(closure D.region,ℝ))
    (hF : ∀x : closure D.region, F x=f x) :
    gradient D hr hball F=fderiv ℝ f z := by
  have E := PDELib.Elliptic.DomainPerron.envelope_eq D.isOpen D.compact hf
    (g:=boundaryData D (boundaryTrace D F)) (fun x hx => by
      rw [show boundaryData D (boundaryTrace D F) x=
        F ⟨x,frontier_subset_closure hx⟩ from boundaryData_apply D _ ⟨x,hx⟩]
      exact (hF ⟨x,frontier_subset_closure hx⟩).symm)
  change fderiv ℝ (field D (boundaryTrace D F)) z=fderiv ℝ f z
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [D.isOpen.mem_nhds (hball (mem_closedBall_self hr.le))] with x hx
  exact E (subset_closure hx)

/-- The constructed bounded map evaluates the actual spatial gradient of Hξ. -/
theorem gradient_regularFunction {D : Domain} {z ξ : ℂ} {r d : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region)
    (hd : 0<d) (hsep : Separated D d ξ) :
    gradient D hr hball (regularFunction D ξ)=fderiv ℝ (regularLift D ξ) z :=
  gradient_eq_of_harmonic D hr hball (regularLift_harmonic hd hsep)
    (regularFunction D ξ) (regularFunction_apply hd hsep)

end PDELibNextR24.HarmonicSpatialDerivative
