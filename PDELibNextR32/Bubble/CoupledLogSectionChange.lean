import PDELibNextR32.Bubble.LogSectionChange
import PDELibNextR29.Bubble.CoupledSmoothAugmentation

/-!
# Logarithmic section changes preserving six actual coupled moments

Original private R32 proofs by OpenAI Codex /root. Scalar logarithmic sections
are the actual R31 fields, not assumed splittings. The two components have
independent scales, centres and logarithmic widths. Their differences from the
old sections have zero physical moments and zero trace. Both off-diagonal
potential terms remain in the actual source. This is a true weak-PDE transfer
for concrete sources, not a coupled concentration branch or uniform inverse.
Retain inherited PDELib, Mathlib and DifferentialGeometry author/license notices.
Personal research use only; no publication, pushing or external transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR32.CoupledLogSectionChange
open PDELibNextR7.MovingProjection
open PDELibNextR27.CoupledJacobi
open PDELibNextR29.CoupledSmoothAugmentation (BubbleData Amplitude)

/-- Only physical parameters and actual support containment are data. -/
structure Data (D : Domain) where
  original : BubbleData D
  width : ℝ
  positive : 0<width
  interior : closedBall original.center
    ((original.scale*Real.exp 1)*Real.exp width)⊆D.region

local instance (D : Domain) : NormedAddCommGroup (Field D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (Field D) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (State D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (State D) := inferInstance

variable (D : Domain) (p q : Data D)

/-- These are exactly the inherited original six normalized physical moments. -/
abbrev moments : State D →L[ℝ] Amplitude :=
  PDELibNextR29.CoupledSmoothAugmentation.moments D p.original q.original

def difference : Amplitude →L[ℝ] State D :=
  (LogSectionChange.difference D p.original.positive p.positive p.original.center).prodMap
    (LogSectionChange.difference D q.original.positive q.positive q.original.center)

def laplaceSource : Amplitude →L[ℝ] State D :=
  (LogSectionChange.laplaceSource D p.original.positive p.positive p.original.center).prodMap
    (LogSectionChange.laplaceSource D q.original.positive q.positive q.original.center)

theorem moments_difference (α : Amplitude) : moments D p q (difference D p q α)=0 :=
  Prod.ext
    (LogSectionChange.moments_difference D p.original.positive p.positive
      p.original.center p.original.interior α.1)
    (LogSectionChange.moments_difference D q.original.positive q.positive
      q.original.center q.original.interior α.2)

theorem moments_shift (u : State D) (α : Amplitude) :
    moments D p q (u-difference D p q α)=moments D p q u := by
  rw [map_sub,moments_difference,sub_zero]

theorem difference_zeroTrace (α : Amplitude) :
    (difference D p q α).1∈PDELibNextR25.DomainPoissonOperator.zeroTrace D ∧
    (difference D p q α).2∈PDELibNextR25.DomainPoissonOperator.zeroTrace D :=
  ⟨LogSectionChange.difference_zeroTrace D p.original.positive p.positive
    p.original.center p.original.interior p.interior α.1,
   LogSectionChange.difference_zeroTrace D q.original.positive q.positive
    q.original.center q.original.interior q.interior α.2⟩

theorem poisson_laplaceSource (α : Amplitude) :
    source D (laplaceSource D p q α)=difference D p q α :=
  Prod.ext
    (LogSectionChange.poisson_laplaceSource D p.original.positive p.positive
      p.original.center p.original.interior p.interior α.1)
    (LogSectionChange.poisson_laplaceSource D q.original.positive q.positive
      q.original.center q.original.interior q.interior α.2)

/-- Actual matrix Jacobi source, with both cross-component terms retained. -/
def defect (a b c d : Field D) : Amplitude →L[ℝ] State D :=
  laplaceSource D p q - ((row D a b).prod (row D c d)).comp (difference D p q)

@[simp] theorem defect_apply (a b c d : Field D) (α : Amplitude) :
    defect D p q a b c d α =
      ((laplaceSource D p q α).1-a*(difference D p q α).1-b*(difference D p q α).2,
       (laplaceSource D p q α).2-c*(difference D p q α).1-d*(difference D p q α).2) := by
  simp only [defect,sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,row_apply,Prod.sub_def,sub_sub]

theorem poisson_defect (a b c d : Field D) (α : Amplitude) :
    source D (defect D p q a b c d α)=jacobi D a b c d (difference D p q α) := by
  change source D (laplaceSource D p q α-
    (row D a b (difference D p q α),row D c d (difference D p q α)))=_
  rw [map_sub,poisson_laplaceSource]
  rfl

theorem difference_isSolution (a b c d : Field D) (α : Amplitude) :
    IsSolution D a b c d (defect D p q a b c d α) (difference D p q α) := by
  rw [isSolution_iff,poisson_defect]

/-- The exact original weak PDE is preserved under this concrete source change. -/
theorem remove_defect_iff (a b c d : Field D) (f u : State D) (α : Amplitude) :
    IsSolution D a b c d (f+defect D p q a b c d α) u ↔
      IsSolution D a b c d f (u-difference D p q α) := by
  rw [isSolution_iff,isSolution_iff,map_add,map_sub,poisson_defect]
  exact sub_eq_iff_eq_add.symm

/-- All six prescribed physical moments survive the source/state transfer. -/
theorem remove_defect_with_moments_iff (a b c d : Field D) (f u : State D)
    (α m : Amplitude) :
    (IsSolution D a b c d (f+defect D p q a b c d α) u ∧ moments D p q u=m) ↔
    (IsSolution D a b c d f (u-difference D p q α) ∧
      moments D p q (u-difference D p q α)=m) := by
  rw [remove_defect_iff,moments_shift]

end PDELibNextR32.CoupledLogSectionChange
