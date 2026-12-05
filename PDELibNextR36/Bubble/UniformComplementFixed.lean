import PDELibNextR29.Bubble.SmoothAugmentedJacobi
import PDELibNextR26.Bubble.JacobiAlternative

/-!
# Actual bounded inverse of the prescribed physical moment-complement operator

Original private PDELib R36 proofs by OpenAI Codex (contributor source_norm_r36).
This intermediate module turns injectivity into invertibility using the actual
identity-minus-compact operator and Mathlib's Fredholm alternative. Mere
Fredholmness is not used as a substitute for surjectivity. The final uniform
module discharges injectivity for the actual concentrating Jacobi family.
All inherited authors and licenses are retained. Personal research use only.
-/
noncomputable section
set_option maxHeartbeats 1200000
open Set Metric
namespace PDELibNextR36.UniformComplementFixed
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR26.JacobiOperator
open PDELibNextR28.BubbleMomentDomain (moments momentsZeroTrace)
open PDELibNextR29.SmoothAugmentedJacobi (Complement operator project multipliers)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

variable (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
  (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)

local instance : NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance : NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- Compact perturbations of identity have index zero: injectivity implies
invertibility by the genuine compact-operator alternative. -/
private theorem isUnit_one_sub_of_injective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (K : E →L[ℝ] E)
    (hK : IsCompactOperator K) (hi : Function.Injective ((1 : E →L[ℝ] E)-K)) : IsUnit ((1 : E →L[ℝ] E)-K) := by
  have hn : ¬Module.End.HasEigenvalue (K : Module.End ℝ E) 1 := by
    intro hh
    obtain ⟨u,hu⟩ := hh.exists_hasEigenvector
    have hf : K u=u := by simpa using hu.apply_eq_smul
    have ha : ((1 : E →L[ℝ] E)-K) u=0 := by change u-K u=0; rw [hf,sub_self]
    exact hu.2 (hi (by simpa only [map_zero] using ha))
  have hr := (hK.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1:ℝ)≠0)).resolve_left hn
  rw [spectrum.mem_resolventSet_iff] at hr
  simpa only [Algebra.algebraMap_eq_smul_one,one_smul] using hr

/-- The actual projected Poisson-potential compact term. -/
def compactPart (V : C(closure D.region,ℝ)) :
    Complement D hδ ξ hball →L[ℝ] Complement D hδ ξ hball :=
  PDELibNextR28.MomentJacobi.compactTerm (E := zeroTrace D) (F := Fin 3 → ℝ)
    (momentsZeroTrace D hδ ξ hball)
    (PDELibNextR29.SmoothBubbleDomain.sectionZeroTrace D hδ ξ hball)
    (PDELibNextR29.SmoothBubbleDomain.momentsZeroTrace_section D hδ ξ hball)
    (PDELibNextR28.BubbleMomentJacobi.zeroPotential D V)

theorem compactPart_compact (V : C(closure D.region,ℝ)) :
    IsCompactOperator (compactPart D hδ ξ hball V) :=
  PDELibNextR28.MomentJacobi.compact (E := zeroTrace D) (F := Fin 3 → ℝ)
    (momentsZeroTrace D hδ ξ hball)
    (PDELibNextR29.SmoothBubbleDomain.sectionZeroTrace D hδ ξ hball)
    (PDELibNextR29.SmoothBubbleDomain.momentsZeroTrace_section D hδ ξ hball)
    (PDELibNextR28.BubbleMomentJacobi.zeroPotential D V)
    (PDELibNextR28.BubbleMomentJacobi.zeroPotential_compact D V)

theorem operator_eq_one_sub (V : C(closure D.region,ℝ)) :
    operator D hδ ξ hball V=(1 : Complement D hδ ξ hball →L[ℝ] Complement D hδ ξ hball)-compactPart D hδ ξ hball V := rfl

/-- The actual projected compact term gives surjectivity once the actual
projected operator is injective. No index-zero premise is omitted. -/
theorem isUnit_operator (V : C(closure D.region,ℝ))
    (hi : Function.Injective (operator D hδ ξ hball V)) :
    IsUnit (operator D hδ ξ hball V) := by
  rw [operator_eq_one_sub] at hi ⊢
  exact isUnit_one_sub_of_injective _ (compactPart_compact D hδ ξ hball V) hi

/-- The genuine bounded operator equivalence, not a supplied inverse. -/
def equivalence (V : C(closure D.region,ℝ))
    (hi : Function.Injective (operator D hδ ξ hball V)) :
    Complement D hδ ξ hball ≃L[ℝ] Complement D hδ ξ hball :=
  ContinuousLinearEquiv.ofUnit (isUnit_operator D hδ ξ hball V hi).unit

@[simp] theorem equivalence_apply (V : C(closure D.region,ℝ))
    (hi : Function.Injective (operator D hδ ξ hball V)) (u : Complement D hδ ξ hball) :
    equivalence D hδ ξ hball V hi u=operator D hδ ξ hball V u := by
  change (isUnit_operator D hδ ξ hball V hi).unit.val u=operator D hδ ξ hball V u
  rw [IsUnit.unit_spec]

/-- Inclusion into actual continuous physical zero-Dirichlet fields. -/
def inclusion : Complement D hδ ξ hball →L[ℝ] C(closure D.region,ℝ) :=
  (zeroTrace D).subtypeL.comp (momentsZeroTrace D hδ ξ hball).ker.subtypeL

/-- A bounded linear complement-state solver for every actual physical source. -/
def stateOperator (V : C(closure D.region,ℝ))
    (hi : Function.Injective (operator D hδ ξ hball V)) :
    C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball :=
  (equivalence D hδ ξ hball V hi).symm.toContinuousLinearMap.comp
    ((project D hδ ξ hball).comp (poissonZeroTrace D))

theorem stateOperator_equation (V f : C(closure D.region,ℝ))
    (hi : Function.Injective (operator D hδ ξ hball V)) :
    operator D hδ ξ hball V (stateOperator D hδ ξ hball V hi f)=
      project D hδ ξ hball (poissonZeroTrace D f) := by
  rw [←equivalence_apply D hδ ξ hball V hi]
  exact (equivalence D hδ ξ hball V hi).apply_symm_apply _

/-- The coefficient solver consists of the actual residual moment functionals. -/
def coefficientOperator (V : C(closure D.region,ℝ))
    (hi : Function.Injective (operator D hδ ξ hball V)) :
    C(closure D.region,ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (moments D hδ ξ hball).comp
    ((jacobi D V).comp ((inclusion D hδ ξ hball).comp (stateOperator D hδ ξ hball V hi))-
      poisson D)

theorem coefficientOperator_apply (V f : C(closure D.region,ℝ))
    (hi : Function.Injective (operator D hδ ξ hball V)) :
    coefficientOperator D hδ ξ hball V hi f=
      multipliers D hδ ξ hball V f
        (((stateOperator D hδ ξ hball V hi f):zeroTrace D):C(closure D.region,ℝ)) := rfl

/-- Joint linear state and coefficient solver. -/
def solutionOperator (V : C(closure D.region,ℝ))
    (hi : Function.Injective (operator D hδ ξ hball V)) :
    C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ) :=
  (stateOperator D hδ ξ hball V hi).prod (coefficientOperator D hδ ξ hball V hi)

theorem solutionOperator_isSolution (V f : C(closure D.region,ℝ))
    (hi : Function.Injective (operator D hδ ξ hball V)) :
    IsJacobiSolution D V
      (f+PDELibNextR29.SmoothBubbleSource.sourceOperator D hδ ξ
        (solutionOperator D hδ ξ hball V hi f).2)
      (((solutionOperator D hδ ξ hball V hi f).1:zeroTrace D):C(closure D.region,ℝ)) := by
  obtain ⟨c,hc⟩ := (PDELibNextR29.SmoothAugmentedJacobi.projected_iff_augmented
    D hδ ξ hball V f (stateOperator D hδ ξ hball V hi f)).mp
      (stateOperator_equation D hδ ξ hball V f hi)
  have he := PDELibNextR29.SmoothAugmentedJacobi.multipliers_eq D hδ ξ hball V f _ c hc
  change IsJacobiSolution D V (f+PDELibNextR29.SmoothBubbleSource.sourceOperator D hδ ξ
    (coefficientOperator D hδ ξ hball V hi f)) _
  rw [coefficientOperator_apply,he]
  exact hc

theorem identify (V f : C(closure D.region,ℝ))
    (hi : Function.Injective (operator D hδ ξ hball V))
    (u : Complement D hδ ξ hball) (c : Fin 3 → ℝ)
    (hu : IsJacobiSolution D V
      (f+PDELibNextR29.SmoothBubbleSource.sourceOperator D hδ ξ c)
      ((u:zeroTrace D):C(closure D.region,ℝ))) :
    (u,c)=solutionOperator D hδ ξ hball V hi f := by
  have he := (PDELibNextR29.SmoothAugmentedJacobi.projected_iff_augmented
    D hδ ξ hball V f u).mpr ⟨c,hu⟩
  have hs : u=stateOperator D hδ ξ hball V hi f :=
    hi (he.trans (stateOperator_equation D hδ ξ hball V f hi).symm)
  apply Prod.ext
  · exact hs
  · change c=coefficientOperator D hδ ξ hball V hi f
    rw [coefficientOperator_apply]
    have hc := PDELibNextR29.SmoothAugmentedJacobi.multipliers_eq D hδ ξ hball V f _ c hu
    simpa only [hs] using hc.symm

/-- Unique actual augmented weak solution for every physical source. -/
theorem existsUnique_solution (V f : C(closure D.region,ℝ))
    (hi : Function.Injective (operator D hδ ξ hball V)) :
    ∃!p : Complement D hδ ξ hball × (Fin 3 → ℝ),
      IsJacobiSolution D V (f+PDELibNextR29.SmoothBubbleSource.sourceOperator D hδ ξ p.2)
        ((p.1:zeroTrace D):C(closure D.region,ℝ)) :=
  ⟨solutionOperator D hδ ξ hball V hi f,solutionOperator_isSolution D hδ ξ hball V f hi,
    fun p hp => identify D hδ ξ hball V f hi p.1 p.2 hp⟩

end PDELibNextR36.UniformComplementFixed
