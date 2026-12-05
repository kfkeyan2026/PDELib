import PDELibNextR29.Bubble.SmoothBubbleSourceBounds
import PDELibNextR28.Bubble.BubbleMomentOperatorParameters

/-!
# Actual moving smooth sections on the fixed zero-trace space

Original private PDELib R43 proofs by OpenAI Codex (contributor smooth_section_r43).
The accepted R29 uniform-norm continuity of the genuine compact smooth basis
is lifted to the original fixed zero-trace Banach space. The actual R28 moment
operator and the actual R29 smooth section give a jointly continuous cross-Gram
operator; its diagonal identity yields a proved local near-identity estimate.
No inverse, kernel equivalence, derivative or concentration branch is assumed.
Reuse: R28 OpenAI Codex (contributor moment_continuity_r28), R29 OpenAI Codex (contributor smooth_parameters_r29) and
OpenAI Codex (contributor smooth_basis_r29), Mathlib contributors and inherited DifferentialGeometry
credits and licenses. Personal research use only; no publication or sending.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR43.SmoothSectionContinuity
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR28.BubbleMomentOperatorParameters (AdmissibleParameter)
open PDELibNextR28.BubbleMomentDomain (momentsZeroTrace)
open PDELibNextR29.SmoothBubbleDomain

local instance (D : Domain) : NormedAddCommGroup C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region, ℝ) := inferInstance

/-- The actual smooth basis retains its zero boundary trace while the parameters move. -/
def basisZeroTrace (D : Domain) (p : AdmissibleParameter D) (i : Fin 3) : zeroTrace D :=
  ⟨basisMap D p.val.property p.val.val.2 i,
    basisMap_mem_zeroTrace D p.val.property p.val.val.2 p.property i⟩

theorem basisZeroTrace_continuous (D : Domain) (i : Fin 3) :
    Continuous (fun p : AdmissibleParameter D => basisZeroTrace D p i) :=
  ((PDELibNextR29.SmoothBubbleSourceBounds.basisMap_continuous D i).comp
    continuous_subtype_val).subtype_mk _

/-- Operator-norm continuity in the fixed original zero-trace space. -/
theorem sectionZeroTrace_continuous (D : Domain) :
    Continuous (fun p : AdmissibleParameter D =>
      sectionZeroTrace D p.val.property p.val.val.2 p.property) := by
  have hs : Continuous (fun p : AdmissibleParameter D =>
      (∑ i : Fin 3, (ContinuousLinearMap.proj i).smulRight (basisZeroTrace D p i) :
        (Fin 3 → ℝ) →L[ℝ] zeroTrace D)) := by
    apply continuous_finsetSum
    intro i _
    exact ((ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) (zeroTrace D))
      (ContinuousLinearMap.proj i)).continuous.comp (basisZeroTrace_continuous D i)
  convert hs using 1
  funext p
  ext a x
  simp [sectionZeroTrace, sectionOperator, basisZeroTrace]

/-- Reference smooth section followed by the target physical moment map. -/
def crossGram (D : Domain) (p q : AdmissibleParameter D) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (momentsZeroTrace D q.val.property q.val.val.2 q.property).comp
    (sectionZeroTrace D p.val.property p.val.val.2 p.property)

/-- Both the reference section and the target moments are actual moving operators. -/
theorem crossGram_continuous (D : Domain) :
    Continuous (fun pq : AdmissibleParameter D × AdmissibleParameter D =>
      crossGram D pq.1 pq.2) :=
  ((PDELibNextR28.BubbleMomentOperatorParameters.momentsZeroTrace_continuous D).comp
    continuous_snd).clm_comp ((sectionZeroTrace_continuous D).comp continuous_fst)

@[simp] theorem crossGram_self (D : Domain) (p : AdmissibleParameter D) :
    crossGram D p p = 1 := by
  apply ContinuousLinearMap.ext
  intro a
  exact momentsZeroTrace_section D p.val.property p.val.val.2 p.property a

/-- A genuine near-identity bound follows from actual operator continuity;
it is not an extra geometric or inverse hypothesis. -/
theorem eventually_crossGram_close (D : Domain) (p : AdmissibleParameter D)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ‖(1 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) - crossGram D p q‖ < ε := by
  have hc : Continuous (fun q : AdmissibleParameter D => crossGram D p q) :=
    (PDELibNextR28.BubbleMomentOperatorParameters.momentsZeroTrace_continuous D).clm_comp_const
      (sectionZeroTrace D p.val.property p.val.val.2 p.property)
  have hn : ContinuousAt
      (fun q : AdmissibleParameter D =>
        ‖(1 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) - crossGram D p q‖) p :=
    (continuous_const.sub hc).norm.continuousAt
  have hzero : ‖(1 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) - crossGram D p p‖ < ε := by
    simpa using hε
  exact hn.eventually_lt continuousAt_const hzero

/-- The fixed-radius half-unit neighbourhood used for a quantitative kernel chart. -/
theorem eventually_crossGram_half (D : Domain) (p : AdmissibleParameter D) :
    ∀ᶠ q in 𝓝 p, ‖(1 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) - crossGram D p q‖ < (1/2 : ℝ) :=
  eventually_crossGram_close D p (by norm_num)

end PDELibNextR43.SmoothSectionContinuity
