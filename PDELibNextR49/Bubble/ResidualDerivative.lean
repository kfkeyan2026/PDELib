import PDELibNextR49.Bubble.ResidualC1

/-!
# Actual scale-centre-load derivative and moving moment defect

Original private PDELib R49 proofs by OpenAI Codex (contributor data_r49).
The parameter derivative is assembled from the checked actual coefficient,
bubble density, original moment operator and actual zero-trace section.
The chain rule for any differentiable local zero of this same residual keeps
both the moving-source contribution and the generally nonzero moving-moment
right side. This is a derivative identity, not an existence assertion for a
branch or a vanishing-multiplier theorem. Preserve inherited source and author
notices. Personal research only; no external publication or transmission.
-/
noncomputable section
open Set Filter
open scoped Topology
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR49.ResidualDerivative
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace poissonZeroTrace)
open PDELibNextR45.NonlinearBlock (State ambientDerivative stateField)
open PDELibNextR38.DetunedStability (expMap)
open ResidualC1 (Parameter data residual)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- Original physical projected coefficient with all physical parameters. -/
def coefficientMap (D : Domain) (q : Parameter) : C(closure D.region,ℝ) :=
  PDELibNextR45.PhysicalCoefficients.coefficient D q.1 q.2

/-- Original bubble density, independent of the physical load. -/
def densityMap (D : Domain) (q : Parameter) : C(closure D.region,ℝ) :=
  PDELibNextR28.BubblePotentialParameters.potential D q.1

/-- Original three moments on the fixed zero-trace space. -/
def momentMap (D : Domain) (q : Parameter) : zeroTrace D →L[ℝ] (Fin 3 → ℝ) :=
  PDELibNextR48.MomentC1.momentsZeroTrace D q.1

/-- Actual Poisson section, exactly old R29 on admitted geometry. -/
def sectionMap (D : Domain) (q : Parameter) : (Fin 3 → ℝ) →L[ℝ] zeroTrace D :=
  SectionC1.sectionZeroTrace D q.1

/-- Actual parameter derivative at a fixed correction and multiplier state. -/
def parameterDerivative (D : Domain) (q : Parameter) (x : State D) :
    Parameter →L[ℝ] State D :=
  (-(poissonZeroTrace D).comp
      (expMap D (stateField D x) • fderiv ℝ (coefficientMap D) q - fderiv ℝ (densityMap D) q) -
    (fderiv ℝ (sectionMap D) q).flip x.2).prod ((fderiv ℝ (momentMap D) q).flip x.1)

/-- No formal differentiation is assumed: C¹ of all actual data proves this derivative. -/
theorem residual_hasFDerivAt_parameter (D : Domain) {q : Parameter} (hq : 0<q.1.1)
    (x : State D) : HasFDerivAt (fun r => residual D r x) (parameterDerivative D q x) q := by
  have hA : HasFDerivAt (coefficientMap D) (fderiv ℝ (coefficientMap D) q) q :=
    ((CoefficientsC1.coefficient_contDiffAt D hq).differentiableAt (by norm_num)).hasFDerivAt
  have hH : HasFDerivAt (densityMap D) (fderiv ℝ (densityMap D) q) q :=
    (((PDELibNextR28.BubblePotentialParameters.potential_contDiffAt D 1 hq).comp q
      contDiffAt_fst).differentiableAt (by norm_num)).hasFDerivAt
  have hS : HasFDerivAt (sectionMap D) (fderiv ℝ (sectionMap D) q) q :=
    (((SectionC1.sectionZeroTrace_contDiffAt D hq).comp q
      contDiffAt_fst).differentiableAt (by norm_num)).hasFDerivAt
  have hM : HasFDerivAt (momentMap D) (fderiv ℝ (momentMap D) q) q :=
    (((PDELibNextR48.MomentC1.momentsZeroTrace_contDiffAt D hq).comp q
      contDiffAt_fst).differentiableAt (by norm_num)).hasFDerivAt
  have hP := (poissonZeroTrace D).hasFDerivAt.comp q
    ((hA.mul_const (expMap D (stateField D x))).sub hH)
  have hSx := hS.clm_apply (hasFDerivAt_const x.2 q)
  have hMx := hM.clm_apply (hasFDerivAt_const x.1 q)
  simp only [ContinuousLinearMap.comp_zero,zero_add] at hSx hMx
  exact ((hP.const_sub x.1).sub hSx).prodMk hMx

/-- Evaluated derivative with the physical multiplication order and all moving terms. -/
theorem parameterDerivative_apply (D : Domain) (q : Parameter) (x : State D) (h : Parameter) :
    parameterDerivative D q x h =
      (-poissonZeroTrace D
        ((fderiv ℝ (coefficientMap D) q h)*expMap D (stateField D x) -
          fderiv ℝ (densityMap D) q h) - (fderiv ℝ (sectionMap D) q h) x.2,
        (fderiv ℝ (momentMap D) q h) x.1) := by
  change (-poissonZeroTrace D
    (expMap D (stateField D x)*(fderiv ℝ (coefficientMap D) q h) -
      fderiv ℝ (densityMap D) q h) - (fderiv ℝ (sectionMap D) q h) x.2,
      (fderiv ℝ (momentMap D) q h) x.1) = _
  rw [mul_comm (expMap D (stateField D x))]

/-- The parameter partial of the genuine joint residual has the assembled value. -/
theorem residual_parameter_partial (D : Domain) {q : Parameter} (hq : 0<q.1.1)
    (x : State D) :
    (fderiv ℝ (fun z : Parameter × State D => residual D z.1 z.2) (q,x)).comp
      (ContinuousLinearMap.inl ℝ Parameter (State D)) = parameterDerivative D q x := by
  have hfull : HasFDerivAt (fun z : Parameter × State D => residual D z.1 z.2)
      (fderiv ℝ (fun z : Parameter × State D => residual D z.1 z.2) (q,x)) (q,x) :=
    ((ResidualC1.residual_contDiffAt D hq x).differentiableAt (by norm_num)).hasFDerivAt
  have hin := (hasFDerivAt_id (𝕜:=ℝ) q).prodMk (hasFDerivAt_const (𝕜:=ℝ) x q)
  have hc : HasFDerivAt (fun r => residual D r x)
      ((fderiv ℝ (fun z : Parameter × State D => residual D z.1 z.2) (q,x)).comp
        (ContinuousLinearMap.inl ℝ Parameter (State D))) q := by
    convert HasFDerivAt.comp q
      (f := fun r : Parameter => (r,x))
      (g := fun z : Parameter × State D => residual D z.1 z.2) hfull hin using 1 <;> rfl
  exact hc.unique (residual_hasFDerivAt_parameter D hq x)

/-- Exact joint tangent, with independent geometric/load and state directions. -/
theorem residual_fderiv_apply (D : Domain) {q : Parameter} (hq : 0<q.1.1)
    (x : State D) (h : Parameter) (v : State D) :
    fderiv ℝ (fun z : Parameter × State D => residual D z.1 z.2) (q,x) (h,v) =
      parameterDerivative D q x h + ambientDerivative D (data D q) x v := by
  have hl := congrArg (fun T : Parameter →L[ℝ] State D => T h)
    (residual_parameter_partial D hq x)
  have hr := congrArg (fun T : State D →L[ℝ] State D => T v)
    (ResidualC1.residual_partial_fderiv D hq x)
  change fderiv ℝ (fun z : Parameter × State D => residual D z.1 z.2) (q,x) (h,0) = _ at hl
  change fderiv ℝ (fun z : Parameter × State D => residual D z.1 z.2) (q,x) (0,v) = _ at hr
  have hs : (h,v) = (h,0) + (0,v) := by simp
  rw [hs,map_add,hl,hr]

/-- Any differentiable local zero satisfies the actual linearized balance.
This hypothesis is discharged by the separate same-selection C¹ theorem. -/
theorem branch_derivative_balance (D : Domain) {q : Parameter} (hq : 0<q.1.1)
    (s : Parameter → State D) (s' : Parameter →L[ℝ] State D)
    (hs : HasFDerivAt s s' q) (hz : ∀ᶠ r in 𝓝 q, residual D r (s r)=0)
    (h : Parameter) :
    ambientDerivative D (data D q) (s q) (s' h) = -parameterDerivative D q (s q) h := by
  have hfull := ((ResidualC1.residual_contDiffAt D hq (s q)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hc := hfull.comp q ((hasFDerivAt_id (𝕜:=ℝ) q).prodMk hs)
  have hc0 : HasFDerivAt (fun r => residual D r (s r)) 0 q :=
    (hasFDerivAt_const (𝕜:=ℝ) (0:State D) q).congr_of_eventuallyEq hz
  have he := congrArg (fun T : Parameter →L[ℝ] State D => T h) (hc.unique hc0)
  change fderiv ℝ (fun z : Parameter × State D => residual D z.1 z.2) (q,s q) (h,s' h)=0 at he
  rw [residual_fderiv_apply D hq] at he
  exact eq_neg_of_add_eq_zero_right he

/-- Expanded true-source response, including the moving moment right side. -/
theorem branch_derivative_balance_explicit (D : Domain) {q : Parameter} (hq : 0<q.1.1)
    (s : Parameter → State D) (s' : Parameter →L[ℝ] State D)
    (hs : HasFDerivAt s s' q) (hz : ∀ᶠ r in 𝓝 q, residual D r (s r)=0)
    (h : Parameter) :
    ambientDerivative D (data D q) (s q) (s' h) =
      (poissonZeroTrace D
        ((fderiv ℝ (coefficientMap D) q h)*expMap D (stateField D (s q)) -
          fderiv ℝ (densityMap D) q h) + (fderiv ℝ (sectionMap D) q h) (s q).2,
        -(fderiv ℝ (momentMap D) q h) (s q).1) := by
  rw [branch_derivative_balance D hq s s' hs hz h,parameterDerivative_apply]
  apply Prod.ext
  · change -(-_ - _) = _ + _
    abel
  · rfl

/-- Geometry variation generally leaves a nonzero moment defect; it is not
legitimate to replace this right-hand side by zero for moving scale/centre. -/
theorem branch_moving_moment (D : Domain) {q : Parameter} (hq : 0<q.1.1)
    (s : Parameter → State D) (s' : Parameter →L[ℝ] State D)
    (hs : HasFDerivAt s s' q) (hz : ∀ᶠ r in 𝓝 q, residual D r (s r)=0)
    (h : Parameter) :
    momentMap D q (s' h).1 = -(fderiv ℝ (momentMap D) q h) (s q).1 := by
  have he := congrArg Prod.snd (branch_derivative_balance_explicit D hq s s' hs hz h)
  exact he

end PDELibNextR49.ResidualDerivative
