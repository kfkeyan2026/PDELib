import PDELibNextR44.Bubble.MovingInverse
import PDELibNextR39.Bubble.DetunedSourceCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The actual semilinear Poisson equation in a fixed ambient space

Original private PDELib R45 proofs by OpenAI Codex (contributor nonlinear_map_r45).
The map uses the accepted physical zero-Dirichlet Poisson operator and actual
pointwise exponential. Moment and section operators can first vary in their
Banach spaces; the original physical parameter embeds continuously into those
data. This does not assert differentiability of the original tent moments.
The state derivative is exactly the augmented Jacobi block from R44. Its
source sign is +Q a, agreeing with the original Gelfand WeakOn convention
Delta U + lambda exp U = -Q a. All inherited authors/notices retained.
Personal research only; no publication or external transmission.
-/
noncomputable section
open Set Metric
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR45.NonlinearBlock
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR26.JacobiOperator
open PDELibNextR28.BubbleMomentOperatorParameters (AdmissibleParameter)
open PDELibNextR28.BubbleMomentDomain (momentsZeroTrace)
open PDELibNextR29.SmoothBubbleDomain (sectionZeroTrace sectionOperator)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR38.DetunedStability (expMap)
open PDELibNextR39.DetunedSourceCalculus (expMap_eq expMap_hasStrictFDerivAt)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

abbrev State (D : Domain) := zeroTrace D × (Fin 3 → ℝ)
abbrev Data (D : Domain) :=
  ((zeroTrace D →L[ℝ] (Fin 3 → ℝ)) × ((Fin 3 → ℝ) →L[ℝ] zeroTrace D)) ×
    (C(closure D.region,ℝ) × C(closure D.region,ℝ))
abbrev Parameter (D : Domain) := AdmissibleParameter D ×
    (C(closure D.region,ℝ) × C(closure D.region,ℝ))

/-- The underlying actual field of an ambient state/multiplier pair. -/
def stateField (D : Domain) : State D →L[ℝ] C(closure D.region,ℝ) :=
  (zeroTrace D).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)

@[simp] theorem stateField_apply (D : Domain) (x : State D) :
    stateField D x=(x.1:C(closure D.region,ℝ)) := rfl

/-- Actual original moments/section, with independently supplied physical source data. -/
def actualData (D : Domain) (z : Parameter D) : Data D :=
  ((momentsZeroTrace D z.1.val.property z.1.val.val.2 z.1.property,
    sectionZeroTrace D z.1.val.property z.1.val.val.2 z.1.property),z.2)

/-- Smooth lifted data do not presume smooth physical tent-moment parameters. -/
theorem actualData_continuous (D : Domain) : Continuous (actualData D) := by
  exact (((PDELibNextR28.BubbleMomentOperatorParameters.momentsZeroTrace_continuous D).comp
    continuous_fst).prodMk
    ((PDELibNextR43.SmoothSectionContinuity.sectionZeroTrace_continuous D).comp
    continuous_fst)).prodMk continuous_snd

/-- Semilinear equation in the original zero-Dirichlet ambient Banach space. -/
def ambientMap (D : Domain) (d : Data D) (x : State D) : State D :=
  (x.1-poissonZeroTrace D (d.2.1*expMap D (stateField D x)-d.2.2)-d.1.2 x.2,
    d.1.1 x.1)

/-- The fixed-ambient Jacobi block with lifted moment/section data. -/
def ambientBlock (D : Domain) (d : Data D) (V : C(closure D.region,ℝ)) :
    State D →L[ℝ] State D :=
  ((ContinuousLinearMap.fst ℝ (zeroTrace D) (Fin 3 → ℝ)-
    (PDELibNextR44.AmbientBlock.potentialZeroTrace D V).comp
      (ContinuousLinearMap.fst ℝ (zeroTrace D) (Fin 3 → ℝ))-
    d.1.2.comp (ContinuousLinearMap.snd ℝ (zeroTrace D) (Fin 3 → ℝ))).prod
    (d.1.1.comp (ContinuousLinearMap.fst ℝ (zeroTrace D) (Fin 3 → ℝ))))

@[simp] theorem ambientBlock_apply (D : Domain) (d : Data D)
    (V : C(closure D.region,ℝ)) (x : State D) :
    ambientBlock D d V x=
      (x.1-poissonZeroTrace D (V*(x.1:C(closure D.region,ℝ)))-d.1.2 x.2,d.1.1 x.1) := rfl

def ambientDerivative (D : Domain) (d : Data D) (x : State D) :
    State D →L[ℝ] State D :=
  ((ContinuousLinearMap.fst ℝ (zeroTrace D) (Fin 3 → ℝ) -
    (poissonZeroTrace D).comp
      ((d.2.1 • (expMap D (stateField D x) •
        (1 : C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ)))).comp
        (stateField D)) -
    d.1.2.comp (ContinuousLinearMap.snd ℝ (zeroTrace D) (Fin 3 → ℝ))).prod
    (d.1.1.comp (ContinuousLinearMap.fst ℝ (zeroTrace D) (Fin 3 → ℝ))))

/-- The Banach exponential derivative is genuine pointwise multiplication. -/
theorem weighted_exp_derivative (D : Domain) (A u : C(closure D.region,ℝ)) :
    ((A • (expMap D u •
      (1 : C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ)))).comp (stateField D))=
      (PDELibNextR44.AmbientBlock.multiply D (A*expMap D u)).comp
        (ContinuousLinearMap.fst ℝ (zeroTrace D) (Fin 3 → ℝ)) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ContinuousMap.ext
  intro q
  change A q*(expMap D u q*(y.1:C(closure D.region,ℝ)) q)=
    (A q*expMap D u q)*(y.1:C(closure D.region,ℝ)) q
  ring

/-- The directly assembled derivative is the original Jacobi potential block. -/
theorem ambientDerivative_eq_block (D : Domain) (d : Data D) (x : State D) :
    ambientDerivative D d x=ambientBlock D d (d.2.1*expMap D (stateField D x)) := by
  unfold ambientDerivative ambientBlock
  rw [weighted_exp_derivative]
  simp only [PDELibNextR44.AmbientBlock.potentialZeroTrace,ContinuousLinearMap.comp_assoc]

/-- The pointwise exponential is smooth in the actual supremum norm. -/
theorem expMap_contDiff (D : Domain) : ContDiff ℝ 1 (expMap D) := by
  have heq : expMap D=NormedSpace.exp := funext (expMap_eq D)
  rw [heq]
  exact (show AnalyticOnNhd ℝ NormedSpace.exp (Set.univ : Set C(closure D.region,ℝ)) from
    fun x _ => NormedSpace.exp_analytic x).contDiff

/-- Joint smoothness of the lifted equation: no geometric regularity is assumed. -/
theorem ambientMap_contDiff (D : Domain) :
    ContDiff ℝ 1 (fun z : Data D × State D => ambientMap D z.1 z.2) := by
  have hu : ContDiff ℝ 1 (fun z : Data D × State D => z.2.1) :=
    contDiff_fst.comp contDiff_snd
  have ha : ContDiff ℝ 1 (fun z : Data D × State D => z.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hf : ContDiff ℝ 1 (fun z : Data D × State D => stateField D z.2) :=
    (stateField D).contDiff.comp contDiff_snd
  have hA : ContDiff ℝ 1 (fun z : Data D × State D => z.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have hH : ContDiff ℝ 1 (fun z : Data D × State D => z.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have he : ContDiff ℝ 1 (fun z : Data D × State D => z.1.1.2) :=
    contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
  have hM : ContDiff ℝ 1 (fun z : Data D × State D => z.1.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
  exact ((hu.sub ((poissonZeroTrace D).contDiff.comp
    ((hA.mul ((expMap_contDiff D).comp hf)).sub hH))).sub (he.clm_apply ha)).prodMk
    (hM.clm_apply hu)

/-- Exact strict state derivative, including the genuine potential and moment block. -/
theorem ambientMap_hasStrictFDerivAt (D : Domain) (d : Data D) (x : State D) :
    HasStrictFDerivAt (ambientMap D d) (ambientDerivative D d x) x := by
  have hu := (ContinuousLinearMap.fst ℝ (zeroTrace D) (Fin 3 → ℝ)).hasStrictFDerivAt (x:=x)
  have ha := (ContinuousLinearMap.snd ℝ (zeroTrace D) (Fin 3 → ℝ)).hasStrictFDerivAt (x:=x)
  have hf := (stateField D).hasStrictFDerivAt (x:=x)
  have hsource := ((expMap_hasStrictFDerivAt D (stateField D x)).comp x hf).const_mul d.2.1
  have hp := (poissonZeroTrace D).hasStrictFDerivAt.comp x (hsource.sub_const d.2.2)
  have he := d.1.2.hasStrictFDerivAt.comp x ha
  have hm := d.1.1.hasStrictFDerivAt.comp x hu
  exact ((hu.sub hp).sub he).prodMk hm

/-- The partial derivative used by the implicit theorem is the same checked block. -/
theorem ambient_partial_fderiv (D : Domain) (d : Data D) (x : State D) :
    (fderiv ℝ (fun z : Data D × State D => ambientMap D z.1 z.2) (d,x)).comp
      (ContinuousLinearMap.inr ℝ (Data D) (State D))=ambientDerivative D d x := by
  have hfull := ((ambientMap_contDiff D).differentiable (by norm_num) (d,x)).hasFDerivAt
  have hin := (hasFDerivAt_const (𝕜:=ℝ) d x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
  have hc := hfull.comp x hin
  have he := hc.unique (ambientMap_hasStrictFDerivAt D d x).hasFDerivAt
  exact he

/-- Original geometric nonlinear equation; no change of physical moments. -/
def map (D : Domain) (z : Parameter D) (x : State D) : State D :=
  ambientMap D (actualData D z) x

@[simp] theorem map_apply (D : Domain) (z : Parameter D) (x : State D) :
    map D z x=
      (x.1-poissonZeroTrace D (z.2.1*expMap D (stateField D x)-z.2.2)-
        sectionZeroTrace D z.1.val.property z.1.val.val.2 z.1.property x.2,
      momentsZeroTrace D z.1.val.property z.1.val.val.2 z.1.property x.1) := rfl

@[simp] theorem actual_ambientDerivative (D : Domain) (z : Parameter D) (x : State D) :
    ambientDerivative D (actualData D z) x=
      PDELibNextR44.AmbientBlock.block D z.1.val.property z.1.val.val.2 z.1.property
        (z.2.1*expMap D (stateField D x)) := by
  rw [ambientDerivative_eq_block]
  rfl

/-- Joint continuity along the original physical parameter space. -/
theorem map_continuous (D : Domain) :
    Continuous (fun z : Parameter D × State D => map D z.1 z.2) := by
  have hu : Continuous (fun z : Parameter D × State D => z.2.1) :=
    continuous_fst.comp continuous_snd
  have ha : Continuous (fun z : Parameter D × State D => z.2.2) :=
    continuous_snd.comp continuous_snd
  have hf : Continuous (fun z : Parameter D × State D => stateField D z.2) :=
    (stateField D).continuous.comp continuous_snd
  have hA : Continuous (fun z : Parameter D × State D => z.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hH : Continuous (fun z : Parameter D × State D => z.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have he : Continuous (fun z : Parameter D × State D =>
      sectionZeroTrace D z.1.1.val.property z.1.1.val.val.2 z.1.1.property) :=
    (PDELibNextR43.SmoothSectionContinuity.sectionZeroTrace_continuous D).comp
      (continuous_fst.comp continuous_fst)
  have hM : Continuous (fun z : Parameter D × State D =>
      momentsZeroTrace D z.1.1.val.property z.1.1.val.val.2 z.1.1.property) :=
    (PDELibNextR28.BubbleMomentOperatorParameters.momentsZeroTrace_continuous D).comp
      (continuous_fst.comp continuous_fst)
  exact ((hu.sub ((poissonZeroTrace D).continuous.comp
    ((hA.mul ((expMap_contDiff D).continuous.comp hf)).sub hH))).sub
    (he.clm_apply ha)).prodMk (hM.clm_apply hu)

/-- The fixed-environment zero is exactly the actual semilinear weak PDE and
original prescribed moment equation, with the true target source Q. -/
theorem map_eq_iff (D : Domain) (z : Parameter D) (u : zeroTrace D)
    (a b : Fin 3 → ℝ) :
    map D z (u,a)=(0,b) ↔
      IsJacobiSolution D 0
        (z.2.1*expMap D (u:C(closure D.region,ℝ))-z.2.2+
          sourceOperator D z.1.val.property z.1.val.val.2 a)
        (u:C(closure D.region,ℝ)) ∧
      momentsZeroTrace D z.1.val.property z.1.val.val.2 z.1.property u=b := by
  rw [map_apply,Prod.mk.injEq,Subtype.ext_iff]
  change ((u:C(closure D.region,ℝ))-poisson D
    (z.2.1*expMap D (u:C(closure D.region,ℝ))-z.2.2)-
    sectionOperator D z.1.val.property z.1.val.val.2 a=0 ∧ _) ↔ _
  rw [isJacobiSolution_iff,jacobi_apply,potential_apply,zero_mul,map_zero,sub_zero,
    map_add,PDELibNextR29.SmoothBubbleSource.poisson_sourceOperator D
      z.1.val.property z.1.val.val.2 z.1.property,
    sub_eq_zero,sub_eq_iff_eq_add,add_comm (sectionOperator _ _ _ a)]

end PDELibNextR45.NonlinearBlock
