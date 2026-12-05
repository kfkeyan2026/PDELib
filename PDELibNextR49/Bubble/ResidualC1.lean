import PDELibNextR49.Bubble.SectionC1
import PDELibNextR49.Bubble.CoefficientsC1
import PDELibNextR48.Bubble.MomentC1
import PDELibNextR45.Bubble.PhysicalBranch

/-!
# Joint C¹ of the actual geometric nonlinear residual

Original private PDELib R49 composition proofs by OpenAI Codex /root.
The actual scale, centre and physical load are inserted into the original
moment, section, projected exponential coefficient and bubble density. Their
proved C¹ properties discharge the data regularity in the accepted R45 ambient
map. Exact identities retain the old physical equation and all three moments.
No kernel, residual or selected-solution C¹ is assumed. The state derivative
is the original checked Jacobi block; this module does not remove multipliers.
All inherited PDELib/Mathlib authors and source notices are retained.
Personal research only; no external publication or transmission.
-/
noncomputable section
open Set Metric
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR49.ResidualC1
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR45.NonlinearBlock (Data State ambientMap ambientDerivative stateField)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

abbrev Parameter := (ℝ × ℂ) × ℝ

/-- Actual geometric data, defined in an ambient parameter vector space. -/
def data (D : Domain) (q : Parameter) : Data D :=
  ((PDELibNextR48.MomentC1.momentsZeroTrace D q.1,SectionC1.sectionZeroTrace D q.1),
    (PDELibNextR45.PhysicalCoefficients.coefficient D q.1 q.2,
      PDELibNextR28.BubblePotentialParameters.potential D q.1))

theorem data_contDiffAt (D : Domain) {q : Parameter} (hq : 0<q.1.1) :
    ContDiffAt ℝ 1 (data D) q := by
  have hm := (PDELibNextR48.MomentC1.momentsZeroTrace_contDiffAt D hq).comp q contDiffAt_fst
  have hs := (SectionC1.sectionZeroTrace_contDiffAt D hq).comp q contDiffAt_fst
  have ha := CoefficientsC1.coefficient_contDiffAt D hq
  have hh := (PDELibNextR28.BubblePotentialParameters.potential_contDiffAt D 1 hq).comp q
    contDiffAt_fst
  exact (hm.prodMk hs).prodMk (ha.prodMk hh)

theorem data_contDiffOn (D : Domain) :
    ContDiffOn ℝ 1 (data D) {q : Parameter | 0<q.1.1} :=
  fun _ hq => (data_contDiffAt D hq).contDiffWithinAt

/-- The real nonlinear residual in geometry, physical load and state. -/
def residual (D : Domain) (q : Parameter) (x : State D) : State D :=
  ambientMap D (data D q) x

theorem residual_contDiffAt (D : Domain) {q : Parameter} (hq : 0<q.1.1)
    (x : State D) :
    ContDiffAt ℝ 1 (fun z : Parameter × State D => residual D z.1 z.2) (q,x) := by
  let f : Parameter × State D → Data D × State D := fun z => (data D z.1,z.2)
  have hf : ContDiffAt ℝ 1 f (q,x) :=
    (((data_contDiffAt D hq).comp (q,x) contDiffAt_fst).prodMk contDiffAt_snd)
  exact (PDELibNextR45.NonlinearBlock.ambientMap_contDiff D).contDiffAt.comp
    (f := f) (q,x) hf

theorem residual_contDiffOn (D : Domain) :
    ContDiffOn ℝ 1 (fun z : Parameter × State D => residual D z.1 z.2)
      {z | 0<z.1.1.1} :=
  fun z hz => (residual_contDiffAt D hz z.2).contDiffWithinAt

/-- The inserted data equal the old physical parameter data exactly. -/
theorem data_eq_original (D : Domain) (z : PDELibNextR45.PhysicalEquation.Parameter D) :
    data D (z.1.val.val,z.2) = PDELibNextR45.NonlinearBlock.actualData D
      (PDELibNextR45.PhysicalEquation.parameter D z) := by
  unfold data PDELibNextR45.NonlinearBlock.actualData PDELibNextR45.PhysicalEquation.parameter
  rw [PDELibNextR48.MomentC1.momentsZeroTrace_eq_original D z.1.val.property z.1.property,
    SectionC1.sectionZeroTrace_eq_original D z.1.val.property z.1.property]

/-- No new physical residual has been substituted for the accepted one. -/
theorem residual_eq_original (D : Domain) (z : PDELibNextR45.PhysicalEquation.Parameter D)
    (x : State D) : residual D (z.1.val.val,z.2) x =
      PDELibNextR45.NonlinearBlock.map D (PDELibNextR45.PhysicalEquation.parameter D z) x := by
  unfold residual PDELibNextR45.NonlinearBlock.map
  rw [data_eq_original]

/-- The actual zero retains the old PDE and original moment interpretation. -/
theorem residual_zero_iff (D : Domain) (z : PDELibNextR45.PhysicalEquation.Parameter D)
    (x : State D) : residual D (z.1.val.val,z.2) x=0 ↔
      PDELibNextR45.PhysicalBranch.IsState D z x := by
  rw [residual_eq_original]
  exact (PDELibNextR45.PhysicalBranch.isState_iff_map D z x).symm

/-- Actual strict state derivative, not a hypothesized tangent. -/
theorem residual_hasStrictFDerivAt_state (D : Domain) (q : Parameter) (x : State D) :
    HasStrictFDerivAt (residual D q) (ambientDerivative D (data D q) x) x :=
  PDELibNextR45.NonlinearBlock.ambientMap_hasStrictFDerivAt D (data D q) x

/-- Exact state partial needed by the parameter implicit-function theorem. -/
theorem residual_partial_fderiv (D : Domain) {q : Parameter} (hq : 0<q.1.1)
    (x : State D) :
    (fderiv ℝ (fun z : Parameter × State D => residual D z.1 z.2) (q,x)).comp
      (ContinuousLinearMap.inr ℝ Parameter (State D)) = ambientDerivative D (data D q) x := by
  have hfull := ((residual_contDiffAt D hq x).differentiableAt (by norm_num)).hasFDerivAt
  have hin := (hasFDerivAt_const (𝕜:=ℝ) q x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
  exact (hfull.comp x hin).unique (residual_hasStrictFDerivAt_state D q x).hasFDerivAt

/-- On admitted geometry the derivative is the original full Jacobi block. -/
theorem derivative_eq_original_block (D : Domain)
    (z : PDELibNextR45.PhysicalEquation.Parameter D) (x : State D) :
    ambientDerivative D (data D (z.1.val.val,z.2)) x =
      PDELibNextR44.AmbientBlock.block D z.1.val.property z.1.val.val.2 z.1.property
        ((PDELibNextR45.PhysicalEquation.parameter D z).2.1 *
          PDELibNextR38.DetunedStability.expMap D (stateField D x)) := by
  rw [data_eq_original]
  exact PDELibNextR45.NonlinearBlock.actual_ambientDerivative D _ x

end PDELibNextR49.ResidualC1
