import PDELibNextR32.Bubble.LogDomain
import PDELibNextR30.Bubble.JacobiSourceTransfer

/-!
# Actual cutoff changes inside the same physical moment complement

Original private PDELib R32 adaptation by OpenAI Codex /root of the accepted
R31 SectionChange proofs by OpenAI Codex /root. Unlike removing a
whole moment section, subtracting the difference of the logarithmic and original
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
namespace PDELibNextR32.LogSectionChange
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR26.JacobiOperator
open PDELibNextR28.BubbleMomentDomain (moments)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

variable (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
  (hbase : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
  (hball : closedBall ξ (((δ*Real.exp 1)*Real.exp T))⊆D.region)

/-- Both sections use the same actual bubble scale and physical moments. -/
def difference : (Fin 3→ℝ)→L[ℝ] C(closure D.region,ℝ) :=
  LogDomain.sectionOperator D hδ hT ξ-PDELibNextR29.SmoothBubbleDomain.sectionOperator D hδ ξ

@[simp] theorem difference_apply (a : Fin 3→ℝ) : difference D hδ hT ξ a=
    LogDomain.sectionOperator D hδ hT ξ a-
      PDELibNextR29.SmoothBubbleDomain.sectionOperator D hδ ξ a := rfl

theorem moments_difference (a : Fin 3→ℝ) :
    moments D hδ ξ hbase (difference D hδ hT ξ a)=0 := by
  rw [difference_apply,map_sub,LogDomain.moments_section D hδ hT ξ hbase,
    PDELibNextR29.SmoothBubbleDomain.moments_section,sub_self]

include hbase hball in
theorem difference_zeroTrace (a : Fin 3→ℝ) : difference D hδ hT ξ a∈zeroTrace D :=
  (zeroTrace D).sub_mem (LogDomain.section_mem_zeroTrace D hδ hT ξ hball a)
    (PDELibNextR29.SmoothBubbleDomain.section_mem_zeroTrace D hδ ξ hbase a)

/-- Changing cutoff changes neither the prescribed moments nor their zero level. -/
theorem moments_shift (u : C(closure D.region,ℝ)) (a : Fin 3→ℝ) :
    moments D hδ ξ hbase (u-difference D hδ hT ξ a)=moments D hδ ξ hbase u := by
  rw [map_sub,moments_difference D hδ hT ξ hbase,sub_zero]

include hbase hball in
theorem shift_zeroTrace {u : C(closure D.region,ℝ)} (hu : u∈zeroTrace D) (a : Fin 3→ℝ) :
    u-difference D hδ hT ξ a∈zeroTrace D :=
  (zeroTrace D).sub_mem hu (difference_zeroTrace D hδ hT ξ hbase hball a)

/-- Bound for the concrete change, independent of scale, radius and original domain. -/
theorem difference_norm : ‖difference D hδ hT ξ‖≤6 := by
  exact (norm_sub_le _ _).trans (by
    have h1 := LogDomain.section_norm D hδ hT ξ
    have h2 := PDELibNextR29.SmoothBubbleDomain.section_norm D hδ ξ
    linarith)

/-- Actual differentiated source for the field difference. -/
def laplaceSource : (Fin 3→ℝ)→L[ℝ] C(closure D.region,ℝ) :=
  LogDomain.sourceOperator D hδ hT ξ-PDELibNextR29.SmoothBubbleSource.sourceOperator D hδ ξ

include hbase hball in
theorem poisson_laplaceSource (a : Fin 3→ℝ) :
    poisson D (laplaceSource D hδ hT ξ a)=difference D hδ hT ξ a := by
  change poisson D (LogDomain.sourceOperator D hδ hT ξ a-
    PDELibNextR29.SmoothBubbleSource.sourceOperator D hδ ξ a)=_
  rw [map_sub,LogDomain.poisson_sourceOperator D hδ hT ξ hball,
    PDELibNextR29.SmoothBubbleSource.poisson_sourceOperator D hδ ξ hbase]
  rfl

def jacobiSource (V : C(closure D.region,ℝ)) : (Fin 3→ℝ)→L[ℝ] C(closure D.region,ℝ) :=
  laplaceSource D hδ hT ξ-
    (ContinuousLinearMap.mul ℝ C(closure D.region,ℝ) V).comp (difference D hδ hT ξ)

@[simp] theorem jacobiSource_apply (V : C(closure D.region,ℝ)) (a : Fin 3→ℝ) :
    jacobiSource D hδ hT ξ V a=laplaceSource D hδ hT ξ a-V*difference D hδ hT ξ a := rfl

include hbase hball in
theorem poisson_jacobiSource (V : C(closure D.region,ℝ)) (a : Fin 3→ℝ) :
    poisson D (jacobiSource D hδ hT ξ V a)=jacobi D V (difference D hδ hT ξ a) := by
  rw [jacobiSource_apply,map_sub,poisson_laplaceSource D hδ hT ξ hbase hball]
  rfl

include hbase hball in
theorem difference_isJacobiSolution (V : C(closure D.region,ℝ)) (a : Fin 3→ℝ) :
    IsJacobiSolution D V (jacobiSource D hδ hT ξ V a) (difference D hδ hT ξ a) := by
  rw [isJacobiSolution_iff,poisson_jacobiSource D hδ hT ξ hbase hball]

include hbase hball in
/-- The exact weak PDE source transfer is valid on the unchanged moment levels. -/
theorem remove_source_iff (V f u : C(closure D.region,ℝ)) (a : Fin 3→ℝ) :
    IsJacobiSolution D V (f+jacobiSource D hδ hT ξ V a) u ↔
      IsJacobiSolution D V f (u-difference D hδ hT ξ a) := by
  rw [isJacobiSolution_iff,isJacobiSolution_iff,map_add,map_sub,
    poisson_jacobiSource D hδ hT ξ hbase hball]
  exact sub_eq_iff_eq_add.symm

include hball in
/-- Both PDE and prescribed physical moment equation are retained exactly. -/
theorem remove_source_with_moments_iff (V f u : C(closure D.region,ℝ))
    (a m : Fin 3→ℝ) :
    (IsJacobiSolution D V (f+jacobiSource D hδ hT ξ V a) u ∧
      moments D hδ ξ hbase u=m) ↔
    (IsJacobiSolution D V f (u-difference D hδ hT ξ a) ∧
      moments D hδ ξ hbase (u-difference D hδ hT ξ a)=m) := by
  rw [remove_source_iff D hδ hT ξ hbase hball,
    moments_shift D hδ hT ξ hbase]

end PDELibNextR32.LogSectionChange
