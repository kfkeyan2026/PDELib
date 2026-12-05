import PDELibNextR44.Bubble.PrescribedMoments
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# A full fixed-ambient inverse of the actual augmented Jacobi block

Original private PDELib R44 proofs by OpenAI Codex (contributor block_r44).
The block uses the original zero-Dirichlet Poisson map, the original three
physical integral moments and their actual smooth compact section. Its
bijectivity is derived from the accepted physical all-source complement
solver, including arbitrary ambient right-hand sides outside the Poisson
range. No target inverse or target solvability is assumed. All inherited
PDELib, Mathlib and DifferentialGeometry authors and licenses are retained.
Personal research only; no publication, push or external transmission.
-/
noncomputable section
open Set Metric
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR44.AmbientBlock
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR26.JacobiOperator
open PDELibNextR28.BubbleMomentDomain (momentsZeroTrace)
open PDELibNextR29.SmoothBubbleDomain (sectionZeroTrace sectionOperator)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR42.TangentComparison (SolverAt)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- Ordinary pointwise multiplication of an actual zero-trace field. -/
def multiply (D : Domain) (V : C(closure D.region,ℝ)) :
    zeroTrace D →L[ℝ] C(closure D.region,ℝ) :=
  (ContinuousLinearMap.mul ℝ C(closure D.region,ℝ) V).comp (zeroTrace D).subtypeL

@[simp] theorem multiply_apply (D : Domain) (V : C(closure D.region,ℝ))
    (u : zeroTrace D) : multiply D V u=V*(u:C(closure D.region,ℝ)) := rfl

/-- The physical potential term with its genuine zero-trace range. -/
def potentialZeroTrace (D : Domain) (V : C(closure D.region,ℝ)) :
    zeroTrace D →L[ℝ] zeroTrace D :=
  (poissonZeroTrace D).comp (multiply D V)

@[simp] theorem potentialZeroTrace_apply (D : Domain) (V : C(closure D.region,ℝ))
    (u : zeroTrace D) : potentialZeroTrace D V u=
      poissonZeroTrace D (V*(u:C(closure D.region,ℝ))) := rfl

/-- The actual augmented Jacobi operator on a fixed ambient Banach product. -/
def block (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V : C(closure D.region,ℝ)) :
    (zeroTrace D × (Fin 3 → ℝ)) →L[ℝ] (zeroTrace D × (Fin 3 → ℝ)) :=
  ((ContinuousLinearMap.fst ℝ (zeroTrace D) (Fin 3 → ℝ) -
    (potentialZeroTrace D V).comp (ContinuousLinearMap.fst ℝ _ _) -
    (sectionZeroTrace D hδ ξ hball).comp (ContinuousLinearMap.snd ℝ _ _)).prod
    ((momentsZeroTrace D hδ ξ hball).comp (ContinuousLinearMap.fst ℝ _ _)))

@[simp] theorem block_apply (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V : C(closure D.region,ℝ)) (u : zeroTrace D) (a : Fin 3 → ℝ) :
    block D hδ ξ hball V (u,a)=
      (u-poissonZeroTrace D (V*(u:C(closure D.region,ℝ)))-
        sectionZeroTrace D hδ ξ hball a,momentsZeroTrace D hδ ξ hball u) := rfl

/-- The block equation with a Poisson input is exactly the original weak PDE
with its actual compact source and prescribed original moments. -/
theorem block_eq_iff (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V f : C(closure D.region,ℝ)) (b : Fin 3 → ℝ)
    (u : zeroTrace D) (a : Fin 3 → ℝ) :
    block D hδ ξ hball V (u,a)=(poissonZeroTrace D f,b) ↔
      IsJacobiSolution D V (f+sourceOperator D hδ ξ a)
        (u:C(closure D.region,ℝ)) ∧ momentsZeroTrace D hδ ξ hball u=b := by
  rw [block_apply,Prod.mk.injEq,Subtype.ext_iff]
  change ((u:C(closure D.region,ℝ))-poisson D (V*(u:C(closure D.region,ℝ)))-
    sectionOperator D hδ ξ a=poisson D f ∧ _) ↔ _
  rw [isJacobiSolution_iff,map_add,
    PDELibNextR29.SmoothBubbleSource.poisson_sourceOperator D hδ ξ hball,
    jacobi_apply,potential_apply,sub_eq_iff_eq_add]


/-- An explicit right inverse on every ambient input, not merely on inputs
in the range of the Poisson map. -/
theorem block_explicit_rightInverse (D : Domain) {δ C : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V : C(closure D.region,ℝ))
    (T : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hT : SolverAt D hδ ξ hball V C T)
    (g : zeroTrace D) (b : Fin 3 → ℝ) :
    let z := PrescribedMoments.solver D hδ ξ hball V T
      (multiply D V g,b-momentsZeroTrace D hδ ξ hball g)
    block D hδ ξ hball V (g+z.1,z.2)=(g,b) := by
  let z := PrescribedMoments.solver D hδ ξ hball V T
    (multiply D V g,b-momentsZeroTrace D hδ ξ hball g)
  have hs := PrescribedMoments.solver_spec D hδ ξ hball V T hT
    (multiply D V g) (b-momentsZeroTrace D hδ ξ hball g)
  have he := (block_eq_iff D hδ ξ hball V (multiply D V g)
    (b-momentsZeroTrace D hδ ξ hball g) z.1 z.2).mpr hs
  have hv := congrArg Prod.fst he
  change z.1-poissonZeroTrace D (V*(z.1:C(closure D.region,ℝ)))-
    sectionZeroTrace D hδ ξ hball z.2=poissonZeroTrace D (V*(g:C(closure D.region,ℝ))) at hv
  change block D hδ ξ hball V (g+z.1,z.2)=(g,b)
  rw [block_apply]
  apply Prod.ext
  · change g+z.1-poissonZeroTrace D (V*((g+z.1):C(closure D.region,ℝ)))-
      sectionZeroTrace D hδ ξ hball z.2=g
    have hlin : poissonZeroTrace D (V*((g+z.1):C(closure D.region,ℝ)))=
        poissonZeroTrace D (V*(g:C(closure D.region,ℝ)))+
        poissonZeroTrace D (V*(z.1:C(closure D.region,ℝ))) := by
      rw [mul_add,map_add]
    rw [hlin]
    calc
      _ = g+(z.1-poissonZeroTrace D (V*(z.1:C(closure D.region,ℝ)))-
        sectionZeroTrace D hδ ξ hball z.2)-
        poissonZeroTrace D (V*(g:C(closure D.region,ℝ))) := by abel
      _ = g := by rw [hv]; abel
  · change momentsZeroTrace D hδ ξ hball (g+z.1)=b
    rw [map_add,hs.2]
    abel

/-- Full ambient surjectivity follows from the physical complement solver. -/
theorem block_surjective (D : Domain) {δ C : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V : C(closure D.region,ℝ))
    (T : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hT : SolverAt D hδ ξ hball V C T) :
    Function.Surjective (block D hδ ξ hball V) := by
  rintro ⟨g,b⟩
  let z := PrescribedMoments.solver D hδ ξ hball V T
    (multiply D V g,b-momentsZeroTrace D hδ ξ hball g)
  exact ⟨(g+z.1,z.2),block_explicit_rightInverse D hδ ξ hball V T hT g b⟩

/-- Uniqueness of the actual PDE and moments excludes every ambient block
kernel vector, including its multiplier component. -/
theorem block_injective (D : Domain) {δ C : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V : C(closure D.region,ℝ))
    (T : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hT : SolverAt D hδ ξ hball V C T) :
    Function.Injective (block D hδ ξ hball V) := by
  have hz : ∀ x : zeroTrace D × (Fin 3 → ℝ),
      block D hδ ξ hball V x=0 → x=0 := by
    rintro ⟨u,a⟩ hx
    have hp : block D hδ ξ hball V (u,a)=(poissonZeroTrace D 0,0) := by
      simpa only [map_zero,Prod.zero_eq_mk] using hx
    have hs := (block_eq_iff D hδ ξ hball V 0 0 u a).mp hp
    have he := PrescribedMoments.solver_unique D hδ ξ hball V T hT 0 0 u a hs.1 hs.2
    simpa only [← Prod.zero_eq_mk,map_zero] using he
  intro x y h
  have hzero : block D hδ ξ hball V (x-y)=0 := by rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (hz (x-y) hzero)

/-- The actual block is a continuous linear equivalence on the fixed ambient
space. The Banach inverse theorem supplies continuity only after both
bijectivity directions have been derived from the physical solver. -/
def equiv (D : Domain) {δ C : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V : C(closure D.region,ℝ))
    (T : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hT : SolverAt D hδ ξ hball V C T) :
    (zeroTrace D × (Fin 3 → ℝ)) ≃L[ℝ] (zeroTrace D × (Fin 3 → ℝ)) :=
  ContinuousLinearEquiv.ofBijective (block D hδ ξ hball V)
    (LinearMap.ker_eq_bot.mpr (block_injective D hδ ξ hball V T hT))
    (LinearMap.range_eq_top.mpr (block_surjective D hδ ξ hball V T hT))

@[simp] theorem equiv_toContinuousLinearMap (D : Domain) {δ C : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V : C(closure D.region,ℝ))
    (T : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hT : SolverAt D hδ ξ hball V C T) :
    (equiv D hδ ξ hball V T hT).toContinuousLinearMap=block D hδ ξ hball V := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

/-- Explicit action on an arbitrary ambient input, exhibiting how the actual
prescribed-moment PDE solver produces the full inverse. -/
theorem equiv_symm_apply (D : Domain) {δ C : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V : C(closure D.region,ℝ))
    (T : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hT : SolverAt D hδ ξ hball V C T) (g : zeroTrace D) (b : Fin 3 → ℝ) :
    let z := PrescribedMoments.solver D hδ ξ hball V T
      (multiply D V g,b-momentsZeroTrace D hδ ξ hball g)
    (equiv D hδ ξ hball V T hT).symm (g,b)=(g+z.1,z.2) := by
  apply (equiv D hδ ξ hball V T hT).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (block_explicit_rightInverse D hδ ξ hball V T hT g b).symm

end PDELibNextR44.AmbientBlock

