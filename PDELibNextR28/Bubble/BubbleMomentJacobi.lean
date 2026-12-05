import PDELibNextR28.Bubble.BubbleMomentDomain
import PDELibNextR28.Bubble.MomentJacobi
import PDELibNextR26.Bubble.JacobiAlternative

/-!
# The actual original-domain Jacobi operator on the physical three-moment space

Original private PDELib R28 proofs by OpenAI Codex /root. The physical moment
map and its section are constructed from actual integrals in BubbleMomentDomain.
The compact term is the actual Dirichlet Poisson solver times the potential.
The domain is the true zero-boundary continuous space, with the three moments
removed. Fredholmness is proved for this prescribed space, not a supplied
arbitrary complement. No projected-kernel classification or uniform inverse
is asserted. The finite-dimensional residual below is a solution-field defect;
the C0 cutoff basis is not identified with a classical PDE source multiplier.
Retain inherited Mathlib, DifferentialGeometry and PDELib provenance notices.
-/
noncomputable section
set_option maxHeartbeats 800000
open Set Metric
namespace PDELibNextR28.BubbleMomentJacobi
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR26.JacobiOperator
open BubbleMomentDomain

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

/-- Actual Poisson potential term, restricted to the original zero-trace space. -/
def zeroPotential (D : Domain) (V : C(closure D.region,ℝ)) :
    zeroTrace D →L[ℝ] zeroTrace D :=
  (poissonZeroTrace D).comp
    ((ContinuousLinearMap.mul ℝ C(closure D.region,ℝ) V).comp (zeroTrace D).subtypeL)

@[simp] theorem zeroPotential_coe (D : Domain) (V : C(closure D.region,ℝ))
    (u : zeroTrace D) :
    (zeroPotential D V u : C(closure D.region,ℝ))=potential D V u := rfl

theorem zeroPotential_compact (D : Domain) (V : C(closure D.region,ℝ)) :
    IsCompactOperator (zeroPotential D V) := by
  have hmap (u : zeroTrace D) : potential D V u∈zeroTrace D :=
    (poissonZeroTrace D (V*(u:C(closure D.region,ℝ)))).property
  exact ((PDELibNextR26.JacobiAlternative.potential_compact D V).comp_clm
    (zeroTrace D).subtypeL).codRestrict hmap (zeroTrace_closed D)

variable (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
  (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)

/-- Zero original boundary trace and the actual three normalized physical moments. -/
abbrev Complement := (momentsZeroTrace D hδ ξ hball).ker

local instance : NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance : NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

abbrev project : zeroTrace D →L[ℝ] Complement D hδ ξ hball :=
  MomentJacobi.project (E := zeroTrace D) (F := Fin 3 → ℝ)
    (momentsZeroTrace D hδ ξ hball)
    (sectionZeroTrace D hδ ξ hball) (momentsZeroTrace_section D hδ ξ hball)

def operator (V : C(closure D.region,ℝ)) :
    Complement D hδ ξ hball →L[ℝ] Complement D hδ ξ hball :=
  MomentJacobi.operator (E := zeroTrace D) (F := Fin 3 → ℝ)
    (momentsZeroTrace D hδ ξ hball)
    (sectionZeroTrace D hδ ξ hball) (momentsZeroTrace_section D hδ ξ hball)
    (zeroPotential D V)

/-- Compact Fredholm structure on the prescribed physical moment space. -/
theorem isFredholm (V : C(closure D.region,ℝ)) :
    (operator D hδ ξ hball V).IsFredholm :=
  MomentJacobi.isFredholm (E := zeroTrace D) (F := Fin 3 → ℝ)
    (momentsZeroTrace D hδ ξ hball) (sectionZeroTrace D hδ ξ hball)
    (momentsZeroTrace_section D hδ ξ hball) (zeroPotential D V)
    (zeroPotential_compact D V)

theorem isClosed_range (V : C(closure D.region,ℝ)) :
    IsClosed ((operator D hδ ξ hball V).range : Set (Complement D hδ ξ hball)) :=
  (isFredholm D hδ ξ hball V).isClosed_range

theorem finiteDimensional_kernel (V : C(closure D.region,ℝ)) :
    FiniteDimensional ℝ (operator D hδ ξ hball V).ker :=
  (isFredholm D hδ ξ hball V).finite_ker

theorem finiteDimensional_cokernel (V : C(closure D.region,ℝ)) :
    FiniteDimensional ℝ
      (Complement D hδ ξ hball ⧸ (operator D hδ ξ hball V).range) := by
  let := (isFredholm D hδ ξ hball V).finite_coker
  infer_instance

theorem zero_moments (u : Complement D hδ ξ hball) :
    momentsZeroTrace D hδ ξ hball (u:zeroTrace D)=0 := u.property

theorem zero_boundary (u : Complement D hδ ξ hball) (x : frontier D.region) :
    ((u:zeroTrace D):C(closure D.region,ℝ))
      ⟨x,frontier_subset_closure x.property⟩=0 :=
  congrArg (fun f : C(frontier D.region,ℝ) => f x) (u:zeroTrace D).property

/-- Exact field residual. It is not a claim that the residual coefficients vanish. -/
theorem equation_iff (V f : C(closure D.region,ℝ))
    (u : Complement D hδ ξ hball) :
    operator D hδ ξ hball V u = project D hδ ξ hball (poissonZeroTrace D f) ↔
      ∃ c : Fin 3 → ℝ, jacobi D V ((u:zeroTrace D):C(closure D.region,ℝ)) =
        poisson D f + sectionOperator D hδ ξ c := by
  change MomentJacobi.operator _ _ _ _ u = MomentJacobi.project _ _ _ _ ↔ _
  rw [MomentJacobi.equation_iff]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,congrArg Subtype.val hc⟩
  · rintro ⟨c,hc⟩
    exact ⟨c,Subtype.ext hc⟩

/-- The remaining three residual moments are precisely what is needed to recover
the original weak PDE. Their vanishing is a separate mathematical obligation. -/
theorem physicalSolution_iff (V f : C(closure D.region,ℝ))
    (u : Complement D hδ ξ hball) :
    IsJacobiSolution D V f ((u:zeroTrace D):C(closure D.region,ℝ)) ↔
      operator D hδ ξ hball V u = project D hδ ξ hball (poissonZeroTrace D f) ∧
      moments D hδ ξ hball
        (jacobi D V ((u:zeroTrace D):C(closure D.region,ℝ))-poisson D f)=0 := by
  rw [isJacobiSolution_iff,equation_iff]
  constructor
  · intro h
    refine ⟨⟨0,by simpa using h⟩,?_⟩
    rw [h,sub_self,map_zero]
  · rintro ⟨⟨c,hc⟩,hm⟩
    rw [hc,add_sub_cancel_left,moments_section] at hm
    simpa [hm] using hc

end PDELibNextR28.BubbleMomentJacobi
