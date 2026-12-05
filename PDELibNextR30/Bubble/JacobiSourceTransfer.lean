import PDELibNextR29.Bubble.SmoothBubbleSource
import PDELibNextR29.Bubble.CoupledSmoothAugmentation
import PDELibNextR26.Bubble.JacobiOperator

/-!
# Actual Jacobi sources of the smooth section and their exact state transfer

Original private PDELib R30 proofs by OpenAI Codex /root. Sources are constructed
as -Δb - Vb (or the actual matrix potential), not prescribed through a response
axiom. The actual Poisson identity proves the weak PDE and transfer formula.
Subtracting the section removes these particular sources but changes the physical
moments. Thus this is not an equivalence of inverses on a fixed moment complement,
nor an identification with every conventional Lyapunov--Schmidt source family.
Retain all inherited PDELib, Mathlib and DifferentialGeometry authors/notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR30.JacobiSourceTransfer
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR26.JacobiOperator
open PDELibNextR29

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

variable (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
  (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)

/-- Actual negative Laplacian source minus the actual potential multiplication. -/
def defect (V : C(closure D.region,ℝ)) :
    (Fin 3→ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  SmoothBubbleSource.sourceOperator D hδ ξ -
    (ContinuousLinearMap.mul ℝ C(closure D.region,ℝ) V).comp
      (SmoothBubbleDomain.sectionOperator D hδ ξ)

@[simp] theorem defect_apply (V : C(closure D.region,ℝ)) (a : Fin 3→ℝ) :
    defect D hδ ξ V a = SmoothBubbleSource.sourceOperator D hδ ξ a -
      V*SmoothBubbleDomain.sectionOperator D hδ ξ a := rfl

include hball in
/-- The response is derived from the actual Dirichlet Poisson solver. -/
theorem poisson_defect (V : C(closure D.region,ℝ)) (a : Fin 3→ℝ) :
    poisson D (defect D hδ ξ V a)=
      jacobi D V (SmoothBubbleDomain.sectionOperator D hδ ξ a) := by
  rw [defect_apply,map_sub,SmoothBubbleSource.poisson_sourceOperator D hδ ξ hball]
  rfl

include hball in
theorem section_isJacobiSolution (V : C(closure D.region,ℝ)) (a : Fin 3→ℝ) :
    IsJacobiSolution D V (defect D hδ ξ V a)
      (SmoothBubbleDomain.sectionOperator D hδ ξ a) := by
  rw [isJacobiSolution_iff,poisson_defect D hδ ξ hball]

include hball in
/-- Removing a defect source is an actual change of the state, not just of names. -/
theorem remove_defect_iff (V f u : C(closure D.region,ℝ)) (a : Fin 3→ℝ) :
    IsJacobiSolution D V (f+defect D hδ ξ V a) u ↔
      IsJacobiSolution D V f (u-SmoothBubbleDomain.sectionOperator D hδ ξ a) := by
  rw [isJacobiSolution_iff,isJacobiSolution_iff,map_add,map_sub,
    poisson_defect D hδ ξ hball]
  exact sub_eq_iff_eq_add.symm 

/-- The state transfer changes the actual three moment coordinates by -a. -/
theorem moments_remove (u : C(closure D.region,ℝ)) (a : Fin 3→ℝ) :
    PDELibNextR28.BubbleMomentDomain.moments D hδ ξ hball
      (u-SmoothBubbleDomain.sectionOperator D hδ ξ a)=
      PDELibNextR28.BubbleMomentDomain.moments D hδ ξ hball u-a := by
  rw [map_sub,SmoothBubbleDomain.moments_section D hδ ξ hball]

/-- On a zero-moment state the shifted state stays in the same complement
exactly when no section has been subtracted. No source-transfer inverse is assumed. -/
theorem zero_moments_remove_iff (u : C(closure D.region,ℝ)) (a : Fin 3→ℝ)
    (hu : PDELibNextR28.BubbleMomentDomain.moments D hδ ξ hball u=0) :
    PDELibNextR28.BubbleMomentDomain.moments D hδ ξ hball
      (u-SmoothBubbleDomain.sectionOperator D hδ ξ a)=0 ↔ a=0 := by
  rw [moments_remove,hu,zero_sub,neg_eq_zero]

/-- The real three-dimensional residual block associated with this section. -/
def momentBlock (V : C(closure D.region,ℝ)) : (Fin 3→ℝ) →L[ℝ] (Fin 3→ℝ) :=
  (PDELibNextR28.BubbleMomentDomain.moments D hδ ξ hball).comp
    ((jacobi D V).comp (SmoothBubbleDomain.sectionOperator D hδ ξ))

theorem momentBlock_apply (V : C(closure D.region,ℝ)) (a : Fin 3→ℝ) :
    momentBlock D hδ ξ hball V a = a-
      PDELibNextR28.BubbleMomentDomain.moments D hδ ξ hball
        (poisson D (V*SmoothBubbleDomain.sectionOperator D hδ ξ a)) := by
  change PDELibNextR28.BubbleMomentDomain.moments D hδ ξ hball
    (SmoothBubbleDomain.sectionOperator D hδ ξ a-poisson D
      (V*SmoothBubbleDomain.sectionOperator D hδ ξ a))=_
  rw [map_sub,SmoothBubbleDomain.moments_section D hδ ξ hball]

theorem momentBlock_eq_poisson_defect (V : C(closure D.region,ℝ)) (a : Fin 3→ℝ) :
    momentBlock D hδ ξ hball V a =
      PDELibNextR28.BubbleMomentDomain.moments D hδ ξ hball
        (poisson D (defect D hδ ξ V a)) := by
  rw [poisson_defect D hδ ξ hball]
  rfl

end PDELibNextR30.JacobiSourceTransfer

namespace PDELibNextR30.CoupledSourceTransfer
open PDELibNextR7.MovingProjection
open PDELibNextR27.CoupledJacobi
open PDELibNextR29.CoupledSmoothAugmentation (BubbleData Amplitude)

variable (D : Domain) (p q : BubbleData D)
local instance : NormedAddCommGroup (State D) := inferInstance
local instance : NormedSpace ℝ (State D) := inferInstance

/-- Actual two-component source of a smooth six-mode state under the matrix PDE. -/
def defect (a b c d : Field D) : Amplitude →L[ℝ] State D :=
  PDELibNextR29.CoupledSmoothAugmentation.sourceOperator D p q - ((row D a b).prod (row D c d)).comp
    (PDELibNextR29.CoupledSmoothAugmentation.sectionOperator D p q)

theorem poisson_defect (a b c d : Field D) (α : Amplitude) :
    source D (defect D p q a b c d α)=jacobi D a b c d (PDELibNextR29.CoupledSmoothAugmentation.sectionOperator D p q α) := by
  change source D (PDELibNextR29.CoupledSmoothAugmentation.sourceOperator D p q α -
    (row D a b (PDELibNextR29.CoupledSmoothAugmentation.sectionOperator D p q α),row D c d (PDELibNextR29.CoupledSmoothAugmentation.sectionOperator D p q α)))=_
  rw [map_sub,PDELibNextR29.CoupledSmoothAugmentation.poisson_source D p q]
  rfl

theorem section_isSolution (a b c d : Field D) (α : Amplitude) :
    IsSolution D a b c d (defect D p q a b c d α) (PDELibNextR29.CoupledSmoothAugmentation.sectionOperator D p q α) := by
  rw [isSolution_iff,poisson_defect]

theorem remove_defect_iff (a b c d : Field D) (f u : State D) (α : Amplitude) :
    IsSolution D a b c d (f+defect D p q a b c d α) u ↔
      IsSolution D a b c d f (u-PDELibNextR29.CoupledSmoothAugmentation.sectionOperator D p q α) := by
  rw [isSolution_iff,isSolution_iff,map_add,map_sub,poisson_defect]
  exact sub_eq_iff_eq_add.symm

theorem moments_remove (u : State D) (α : Amplitude) :
    PDELibNextR29.CoupledSmoothAugmentation.moments D p q (u-PDELibNextR29.CoupledSmoothAugmentation.sectionOperator D p q α)=PDELibNextR29.CoupledSmoothAugmentation.moments D p q u-α := by
  rw [map_sub,PDELibNextR29.CoupledSmoothAugmentation.moments_section D p q]

theorem zero_moments_remove_iff (u : State D) (α : Amplitude)
    (hu : PDELibNextR29.CoupledSmoothAugmentation.moments D p q u=0) :
    PDELibNextR29.CoupledSmoothAugmentation.moments D p q (u-PDELibNextR29.CoupledSmoothAugmentation.sectionOperator D p q α)=0 ↔ α=0 := by
  rw [moments_remove,hu,zero_sub,neg_eq_zero]

end PDELibNextR30.CoupledSourceTransfer
