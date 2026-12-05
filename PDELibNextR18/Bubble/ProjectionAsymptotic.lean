import PDELibNextR18.Bubble.ProjectionAsymptoticData
import PDELibNextR14.Bubble.ProjectionJointDerivative

/-!
# Uniform small-scale asymptotics of the actual Perron correction

Original private PDELib R18 proofs by OpenAI Codex, 2026. The coefficient and
all derivatives below are the constructed Perron lifts. Boundary Taylor
estimates and its norm-one bound give value and derivative estimates uniformly
as positive squared scale tends to zero, on the entire closed domain.
No spatial/parameter mixed regularity or Robin-Hessian assertion is made.
The older positive-scale family is zero-default at nonpositive scale; we do not
claim it is continuous or differentiable at zero. Retain inherited attribution.
-/
noncomputable section
open Set Real InnerProductSpace
namespace PDELibNextR18.ProjectionAsymptotic
open PDELibNextR7.MovingProjection
open PDELibNextR8 HarmonicLift HarmonicCenter
open PDELibNextR13 ProjectionScale
open PDELibNextR14 ProjectionJointData
open PDELibNextR18.ProjectionAsymptoticData

def limitBoundary (D : Domain) {d : ℝ} {ξ : ℂ}
    (hd : 0 < d) (hsep : Separated D d ξ) : C(frontier D.region,ℝ) :=
  ⟨fun z => limitSlope ξ z,
    continuousOn_iff_continuous_domRestrict.mp (limitSlope_continuous hd hsep)⟩

/-- The first correction coefficient is an actual harmonic extension. -/
def limitFunction (D : Domain) {d : ℝ} {ξ : ℂ}
    (hd : 0 < d) (hsep : Separated D d ξ) : C(closure D.region,ℝ) :=
  operator D (limitBoundary D hd hsep)

theorem limitFunction_trace {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0 < d) (hsep : Separated D d ξ) (z : frontier D.region) :
    limitFunction D hd hsep ⟨z,frontier_subset_closure z.property⟩ = limitSlope ξ z :=
  extend_trace D (limitBoundary D hd hsep) z

theorem limitFunction_harmonic {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0 < d) (hsep : Separated D d ξ) :
    HarmonicContOnCl (lift D (limitSlope ξ)) D.region :=
  (lift_spec D (limitSlope_continuous hd hsep)).1

theorem limitFunction_apply {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0 < d) (hsep : Separated D d ξ) (z : closure D.region) :
    limitFunction D hd hsep z = lift D (limitSlope ξ) z := by
  have hs := lift_spec D (limitSlope_continuous hd hsep)
  apply (PDELib.Elliptic.DomainPerron.envelope_eq D.isOpen D.compact hs.1
    (fun x hx => ?_)) z.property
  rw [hs.2 hx]
  simp only [boundaryData,dite_eq_left hx]
  rfl

theorem norm_limitFunction_le {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0 < d) (hsep : Separated D d ξ) :
    ‖limitFunction D hd hsep‖ ≤ 2/d^2 := by
  apply (norm_extend_le D _).trans
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖2/sqDist ξ z‖ ≤ 2/d^2
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold sqDist; positivity)]
  exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hd)
    ((sq_le_sq₀ hd.le (norm_nonneg _)).mpr (hsep z z.property))

def regularBoundary (D : Domain) {d : ℝ} {ξ : ℂ}
    (hd : 0 < d) (hsep : Separated D d ξ) : C(frontier D.region,ℝ) :=
  ⟨fun z => regularData ξ z,
    continuousOn_iff_continuous_domRestrict.mp (regularData_continuous hd hsep)⟩

theorem regularFunction_eq_operator {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0 < d) (hsep : Separated D d ξ) :
    regularFunction D ξ = operator D (regularBoundary D hd hsep) := by
  simp only [regularFunction,dite_eq_left (regularData_continuous hd hsep)]
  rfl

def positiveBoundary (D : Domain) {a : ℝ} (ha : 0 < a) (ξ : ℂ) :
    C(frontier D.region,ℝ) :=
  ⟨fun z => ProjectionScale.data a ξ z,
    (ProjectionScale.data_continuous ha ξ).comp continuous_subtype_val⟩

theorem family_eq_operator (D : Domain) {a : ℝ} (ha : 0 < a) (ξ : ℂ) :
    ProjectionJoint.family D (a,ξ) = operator D (positiveBoundary D ha ξ) := by
  simp only [ProjectionJoint.family,ProjectionScale.family,dite_eq_left ha]
  rfl

theorem data_sub_regular {a : ℝ} {ξ z : ℂ} (ha : 0 ≤ a) (hz : 0 < sqDist ξ z) :
    ProjectionScale.data a ξ z-regularData ξ z = defectData a ξ z := by
  have hpos : 0 < 1+a/sqDist ξ z := by positivity
  have he : a+sqDist ξ z = sqDist ξ z*(1+a/sqDist ξ z) := by field_simp; ring
  unfold ProjectionScale.data regularData defectData
  rw [he,Real.log_mul hz.ne' hpos.ne']
  ring

/-- Second-order value remainder for the same actual positive-scale family. -/
theorem family_remainder_bound {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0 < a) (hd : 0 < d) (hsep : Separated D d ξ) (hsmall : a ≤ d^2/2) :
    ‖ProjectionJoint.family D (a,ξ)-regularFunction D ξ-a • limitFunction D hd hsep‖
      ≤ (4/d^4)*a^2 := by
  rw [family_eq_operator D ha ξ,regularFunction_eq_operator hd hsep]
  change ‖operator D (positiveBoundary D ha ξ)-operator D (regularBoundary D hd hsep)-
    a • operator D (limitBoundary D hd hsep)‖ ≤ _
  rw [← map_smul,← map_sub,← map_sub]
  apply (norm_extend_le D _).trans
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖ProjectionScale.data a ξ z-regularData ξ z-a*limitSlope ξ z‖ ≤ _
  rw [Real.norm_eq_abs,data_sub_regular ha.le (distance_positive hd hsep z.property)]
  exact defectData_remainder ha.le hd hsmall (hsep z z.property)

/-- The estimate is for the original physical zero-Dirichlet projection. -/
theorem projected_remainder_bound {D : Domain} {a d : ℝ} {ξ z : ℂ}
    (ha : 0 < a) (hd : 0 < d) (hsep : Separated D d ξ) (hsmall : a ≤ d^2/2)
    (hz : z ∈ closure D.region) :
    |projected D a ξ z-(core a ξ z+regularLift D ξ z+
      a*limitFunction D hd hsep ⟨z,hz⟩)| ≤ (4/d^4)*a^2 := by
  have H := ((ProjectionJoint.family D (a,ξ)-regularFunction D ξ-
    a • limitFunction D hd hsep).norm_coe_le_norm ⟨z,hz⟩).trans
      (family_remainder_bound ha hd hsep hsmall)
  change ‖ProjectionJoint.family D (a,ξ) ⟨z,hz⟩-regularFunction D ξ ⟨z,hz⟩-
    a*limitFunction D hd hsep ⟨z,hz⟩‖ ≤ _ at H
  rw [ProjectionJoint.family_apply D ha,regularFunction_apply hd hsep,Real.norm_eq_abs] at H
  rw [ProjectionScaleDerivative.projected_eq ha hd hsep hz]
  convert H using 1; congr 1; ring

/-- The first actual scale derivative has a finite uniform limit as a↓0. -/
theorem scaleDerivative_limit_bound {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0 < a) (hd : 0 < d) (hsep : Separated D d ξ) :
    ‖ProjectionScale.derivativeFunction D ξ ha-limitFunction D hd hsep‖ ≤ (2/d^4)*a := by
  change ‖operator D _-operator D _‖ ≤ _
  rw [← map_sub]
  apply (norm_extend_le D _).trans
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖ProjectionScale.slope a ξ z-limitSlope ξ z‖ ≤ _
  rw [Real.norm_eq_abs]
  exact slope_sub_limit_bound ha.le hd (hsep z z.property)

/-- The actual centre derivative of the same positive-scale correction. -/
def centerDerivative (D : Domain) {a : ℝ} (ha : 0 < a) (ξ : ℂ) :
    ℂ →L[ℝ] C(closure D.region,ℝ) :=
  (ProjectionJoint.derivativeMap D (p := (a,ξ)) ha).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)

theorem family_center_hasFDerivAt (D : Domain) {a : ℝ} (ha : 0 < a) (ξ : ℂ) :
    HasFDerivAt (fun η => ProjectionJoint.family D (a,η)) (centerDerivative D ha ξ) ξ := by
  have hp : HasFDerivAt (fun η : ℂ => (a,η)) (ContinuousLinearMap.inr ℝ ℝ ℂ) ξ := by
    convert (hasFDerivAt_const a ξ).prodMk (hasFDerivAt_id ξ) using 1 <;> rfl
  exact (ProjectionJoint.family_hasFDerivAt D (p := (a,ξ)) ha).comp ξ hp

/-- Uniform O(a) convergence of centre derivatives to the regular harmonic lift. -/
theorem centerDerivative_limit_bound {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0 < a) (hd : 0 < d) (hsep : Separated D d ξ) :
    ‖centerDerivative D ha ξ-HarmonicCenter.centerDerivative D hd hsep‖ ≤ (4/d^3)*a := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  change ‖operator D (ProjectionJoint.boundaryDerivative D (p := (a,ξ)) ha (0,h))-
    operator D (HarmonicCenter.boundaryDerivative D hd hsep h)‖ ≤ _
  rw [← map_sub]
  apply (norm_extend_le D _).trans
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖variation (a,ξ) (0,h) z-linearData ξ h z‖ ≤ _
  rw [Real.norm_eq_abs]
  exact centerVariation_sub_bound ha.le hd (hsep z z.property)

end PDELibNextR18.ProjectionAsymptotic
