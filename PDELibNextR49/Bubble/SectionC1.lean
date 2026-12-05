import PDELibNextR30.Bubble.BanachParametersBubble

/-!
# C¹ of the actual zero-trace three-mode section

Original private PDELib R49 proofs by OpenAI Codex (contributor data_r49).
The accepted genuine source family is composed with the fixed zero-Dirichlet
Poisson operator. The result equals the original R29 section whenever its
original support-ball condition holds. No source, section, inverse or C¹
regularity is assumed. Inherited PDELib, DifferentialGeometry and Mathlib
source and author notices are retained. Personal research only; no external
publication or transmission.
-/
noncomputable section
open Set Metric
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR49.SectionC1
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator

abbrev Parameter := ℝ × ℂ
local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- Ambient section obtained from the original actual compact source. -/
def sectionZeroTrace (D : Domain) (p : Parameter) : (Fin 3 → ℝ) →L[ℝ] zeroTrace D :=
  (poissonZeroTrace D).comp (PDELibNextR30.BanachParametersBubble.sourceOperator D p)

/-- The actual zero-boundary section is C¹ in operator norm at positive scale. -/
theorem sectionZeroTrace_contDiffOn (D : Domain) :
    ContDiffOn ℝ 1 (sectionZeroTrace D) {p : Parameter | 0<p.1} :=
  contDiffOn_const.clm_comp (PDELibNextR30.BanachParametersBubble.sourceOperator_contDiffOn D)

theorem sectionZeroTrace_contDiffAt (D : Domain) {p : Parameter} (hp : 0<p.1) :
    ContDiffAt ℝ 1 (sectionZeroTrace D) p :=
  (sectionZeroTrace_contDiffOn D).contDiffAt
    ((isOpen_lt continuous_const continuous_fst).mem_nhds hp)

/-- Exact equality with the original physical section; its support condition is retained. -/
theorem sectionZeroTrace_eq_original (D : Domain) {p : Parameter} (hp : 0<p.1)
    (hball : closedBall p.2 (2*(p.1*Real.exp 1))⊆D.region) :
    sectionZeroTrace D p = PDELibNextR29.SmoothBubbleDomain.sectionZeroTrace D hp p.2 hball := by
  apply ContinuousLinearMap.ext
  intro a
  apply Subtype.ext
  change poisson D (PDELibNextR30.BanachParametersBubble.sourceOperator D p a) =
    PDELibNextR29.SmoothBubbleDomain.sectionOperator D hp p.2 a
  rw [PDELibNextR30.BanachParametersBubble.sourceOperator_eq D hp]
  exact PDELibNextR29.SmoothBubbleSource.poisson_sourceOperator D hp p.2 hball a

end PDELibNextR49.SectionC1
