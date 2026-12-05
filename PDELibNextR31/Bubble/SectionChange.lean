import PDELibNextR31.Bubble.ExpandedDomain
import PDELibNextR30.Bubble.JacobiSourceTransfer

/-!
# Actual cutoff changes inside the same physical moment complement

Original private PDELib R31 proofs by OpenAI Codex /root. Unlike removing a
whole moment section, subtracting the difference of the enlarged and original
sections preserves the original moments. Its actual Laplacian and Jacobi
sources are constructed below and the original weak PDE transfer is proved
from the genuine Poisson response. This is an exact change of an explicitly
constructed source/state pair, not a concentration-uniform inverse or an
unproved equivalence to an arbitrary conventional LS source family.
Preserve all inherited PDELib, Mathlib and DifferentialGeometry author/license
notices. Personal research use only; no external publication or transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR31.SectionChange
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR26.JacobiOperator
open PDELibNextR28.BubbleMomentDomain (moments)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

variable (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (hR1 : 1≤R) (ξ : ℂ)
  (hbase : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
  (hball : closedBall ξ (2*((R*δ)*Real.exp 1))⊆D.region)

/-- Both sections use the same actual bubble scale and physical moments. -/
def difference : (Fin 3→ℝ)→L[ℝ] C(closure D.region,ℝ) :=
  ExpandedDomain.sectionOperator D hδ hR ξ-PDELibNextR29.SmoothBubbleDomain.sectionOperator D hδ ξ

@[simp] theorem difference_apply (a : Fin 3→ℝ) : difference D hδ hR ξ a=
    ExpandedDomain.sectionOperator D hδ hR ξ a-
      PDELibNextR29.SmoothBubbleDomain.sectionOperator D hδ ξ a := rfl

include hR1 in
theorem moments_difference (a : Fin 3→ℝ) :
    moments D hδ ξ hbase (difference D hδ hR ξ a)=0 := by
  rw [difference_apply,map_sub,ExpandedDomain.moments_section D hδ hR hR1 ξ hbase,
    PDELibNextR29.SmoothBubbleDomain.moments_section,sub_self]

include hbase hball in
theorem difference_zeroTrace (a : Fin 3→ℝ) : difference D hδ hR ξ a∈zeroTrace D :=
  (zeroTrace D).sub_mem (ExpandedDomain.section_mem_zeroTrace D hδ hR ξ hball a)
    (PDELibNextR29.SmoothBubbleDomain.section_mem_zeroTrace D hδ ξ hbase a)

include hR1 in
/-- Changing cutoff changes neither the prescribed moments nor their zero level. -/
theorem moments_shift (u : C(closure D.region,ℝ)) (a : Fin 3→ℝ) :
    moments D hδ ξ hbase (u-difference D hδ hR ξ a)=moments D hδ ξ hbase u := by
  rw [map_sub,moments_difference D hδ hR hR1 ξ hbase,sub_zero]

include hbase hball in
theorem shift_zeroTrace {u : C(closure D.region,ℝ)} (hu : u∈zeroTrace D) (a : Fin 3→ℝ) :
    u-difference D hδ hR ξ a∈zeroTrace D :=
  (zeroTrace D).sub_mem hu (difference_zeroTrace D hδ hR ξ hbase hball a)

/-- Bound for the concrete change, independent of scale, radius and original domain. -/
theorem difference_norm : ‖difference D hδ hR ξ‖≤6 := by
  exact (norm_sub_le _ _).trans (by
    have h1 := ExpandedDomain.section_norm D hδ hR ξ
    have h2 := PDELibNextR29.SmoothBubbleDomain.section_norm D hδ ξ
    linarith)

/-- Actual differentiated source for the field difference. -/
def laplaceSource : (Fin 3→ℝ)→L[ℝ] C(closure D.region,ℝ) :=
  ExpandedDomain.sourceOperator D hδ hR ξ-PDELibNextR29.SmoothBubbleSource.sourceOperator D hδ ξ

include hbase hball in
theorem poisson_laplaceSource (a : Fin 3→ℝ) :
    poisson D (laplaceSource D hδ hR ξ a)=difference D hδ hR ξ a := by
  change poisson D (ExpandedDomain.sourceOperator D hδ hR ξ a-
    PDELibNextR29.SmoothBubbleSource.sourceOperator D hδ ξ a)=_
  rw [map_sub,ExpandedDomain.poisson_sourceOperator D hδ hR ξ hball,
    PDELibNextR29.SmoothBubbleSource.poisson_sourceOperator D hδ ξ hbase]
  rfl

def jacobiSource (V : C(closure D.region,ℝ)) : (Fin 3→ℝ)→L[ℝ] C(closure D.region,ℝ) :=
  laplaceSource D hδ hR ξ-
    (ContinuousLinearMap.mul ℝ C(closure D.region,ℝ) V).comp (difference D hδ hR ξ)

@[simp] theorem jacobiSource_apply (V : C(closure D.region,ℝ)) (a : Fin 3→ℝ) :
    jacobiSource D hδ hR ξ V a=laplaceSource D hδ hR ξ a-V*difference D hδ hR ξ a := rfl

include hbase hball in
theorem poisson_jacobiSource (V : C(closure D.region,ℝ)) (a : Fin 3→ℝ) :
    poisson D (jacobiSource D hδ hR ξ V a)=jacobi D V (difference D hδ hR ξ a) := by
  rw [jacobiSource_apply,map_sub,poisson_laplaceSource D hδ hR ξ hbase hball]
  rfl

include hbase hball in
theorem difference_isJacobiSolution (V : C(closure D.region,ℝ)) (a : Fin 3→ℝ) :
    IsJacobiSolution D V (jacobiSource D hδ hR ξ V a) (difference D hδ hR ξ a) := by
  rw [isJacobiSolution_iff,poisson_jacobiSource D hδ hR ξ hbase hball]

include hbase hball in
/-- The exact weak PDE source transfer is valid on the unchanged moment levels. -/
theorem remove_source_iff (V f u : C(closure D.region,ℝ)) (a : Fin 3→ℝ) :
    IsJacobiSolution D V (f+jacobiSource D hδ hR ξ V a) u ↔
      IsJacobiSolution D V f (u-difference D hδ hR ξ a) := by
  rw [isJacobiSolution_iff,isJacobiSolution_iff,map_add,map_sub,
    poisson_jacobiSource D hδ hR ξ hbase hball]
  exact sub_eq_iff_eq_add.symm

include hR1 hball in
/-- Both PDE and prescribed physical moment equation are retained exactly. -/
theorem remove_source_with_moments_iff (V f u : C(closure D.region,ℝ))
    (a m : Fin 3→ℝ) :
    (IsJacobiSolution D V (f+jacobiSource D hδ hR ξ V a) u ∧
      moments D hδ ξ hbase u=m) ↔
    (IsJacobiSolution D V f (u-difference D hδ hR ξ a) ∧
      moments D hδ ξ hbase (u-difference D hδ hR ξ a)=m) := by
  rw [remove_source_iff D hδ hR ξ hbase hball,
    moments_shift D hδ hR hR1 ξ hbase]

end PDELibNextR31.SectionChange
