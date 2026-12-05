import PDELibNextR44.Bubble.AmbientBlock
import PDELibNextR43.Bubble.SmoothSectionContinuity
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Local moving inverses of the actual physical augmented Jacobi equation

Original private PDELib R44 proofs by OpenAI Codex (contributor moving_r44).
The operator lives on the fixed zero-trace space times the original three
moment coefficients. Actual moment and smooth-section continuity, together
with actual Poisson multiplication, yields a genuinely open set of solvable
moving parameters. The source in every target PDE is the target source Q_q.
The reference inverse is supplied by R44 AmbientBlock from the proved R41
physical all-source solver; the openness argument assumes no target inverse.
These are local positive-scale results, not estimates uniform as scale tends
to zero, parameter differentiability or closure of the reduced equation.
Credits: inherited PDELib, DifferentialGeometry and Mathlib authors; the
Banach-algebra openness/continuity tools of Mathlib retain their notices.
Personal research use only; no publication, push or external transmission.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR44.MovingInverse
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR26.JacobiOperator (IsJacobiSolution)
open PDELibNextR28.BubbleMomentOperatorParameters (AdmissibleParameter)
open PDELibNextR28.BubbleMomentDomain (momentsZeroTrace)
open PDELibNextR29.SmoothBubbleDomain (sectionZeroTrace)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR43.SmoothSectionContinuity
open AmbientBlock

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- The actual admissible positive scale/centre and an independent actual potential. -/
abbrev Parameter (D : Domain) := AdmissibleParameter D × C(closure D.region,ℝ)

/-- The ambient state and original multiplier coefficients, with fixed Banach topology. -/
abbrev State (D : Domain) := zeroTrace D × (Fin 3 → ℝ)

/-- The actual operator at its target geometric and potential parameters. -/
def operator (D : Domain) (z : Parameter D) : State D →L[ℝ] State D :=
  block D z.1.val.property z.1.val.val.2 z.1.property z.2

/-- Ordinary multiplication varies in the genuine operator norm. -/
theorem multiply_continuous (D : Domain) :
    Continuous (multiply D) :=
  (ContinuousLinearMap.mul ℝ C(closure D.region,ℝ)).continuous.clm_comp_const
    (zeroTrace D).subtypeL

/-- Poisson-composed physical multiplication retains operator-norm continuity. -/
theorem potentialZeroTrace_continuous (D : Domain) :
    Continuous (potentialZeroTrace D) := by
  exact Continuous.clm_comp (𝕜:=ℝ) (E:=zeroTrace D)
    (F:=C(closure D.region,ℝ)) (G:=zeroTrace D)
    continuous_const (multiply_continuous D)

/-- Scale, centre and potential all move in the original operator, on fixed spaces. -/
theorem operator_continuous (D : Domain) : Continuous (operator D) := by
  have hp : Continuous (fun z : Parameter D => potentialZeroTrace D z.2) :=
    (potentialZeroTrace_continuous D).comp continuous_snd
  have he : Continuous (fun z : Parameter D =>
      sectionZeroTrace D z.1.val.property z.1.val.val.2 z.1.property) :=
    (sectionZeroTrace_continuous D).comp continuous_fst
  have hm : Continuous (fun z : Parameter D =>
      momentsZeroTrace D z.1.val.property z.1.val.val.2 z.1.property) :=
    (PDELibNextR28.BubbleMomentOperatorParameters.momentsZeroTrace_continuous D).comp
      continuous_fst
  have hfixed : Continuous (fun _ : Parameter D =>
      ContinuousLinearMap.fst ℝ (zeroTrace D) (Fin 3 → ℝ)) := continuous_const
  have hpotential := hp.clm_comp_const
    (ContinuousLinearMap.fst ℝ (zeroTrace D) (Fin 3 → ℝ))
  have hsection := he.clm_comp_const
    (ContinuousLinearMap.snd ℝ (zeroTrace D) (Fin 3 → ℝ))
  have hfirst : Continuous (fun z : Parameter D =>
      ContinuousLinearMap.fst ℝ (zeroTrace D) (Fin 3 → ℝ) -
      (potentialZeroTrace D z.2).comp (ContinuousLinearMap.fst ℝ _ _) -
      (sectionZeroTrace D z.1.val.property z.1.val.val.2 z.1.property).comp
        (ContinuousLinearMap.snd ℝ _ _)) :=
    (hfixed.sub hpotential).sub hsection
  have hsecond := hm.clm_comp_const (ContinuousLinearMap.fst ℝ (zeroTrace D) (Fin 3 → ℝ))
  exact (ContinuousLinearMap.prodL (𝕜:=ℝ) (E:=State D)
    (F:=zeroTrace D) (G:=Fin 3 → ℝ) ℝ).continuous.comp (hfirst.prodMk hsecond)

/-- This open set is proved from actual operators, not supplied as geometry. -/
def solvable (D : Domain) : Set (Parameter D) :=
  {z | (operator D z).IsInvertible}

theorem solvable_isOpen (D : Domain) : IsOpen (solvable D) :=
  ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (operator_continuous D)

/-- A proved reference inverse gives a true neighbourhood of moving solvability. -/
theorem eventually_invertible (D : Domain) (z₀ : Parameter D)
    (h₀ : (operator D z₀).IsInvertible) :
    ∀ᶠ z in 𝓝 z₀, (operator D z).IsInvertible :=
  (solvable_isOpen D).eventually_mem h₀

/-- Actual physical forcing and prescribed moments enter the fixed ambient block. -/
def input (D : Domain) :
    (C(closure D.region,ℝ) × (Fin 3 → ℝ)) →L[ℝ] State D :=
  (poissonZeroTrace D).prodMap (ContinuousLinearMap.id ℝ (Fin 3 → ℝ))

@[simp] theorem input_apply (D : Domain) (f : C(closure D.region,ℝ)) (b : Fin 3 → ℝ) :
    input D (f,b)=(poissonZeroTrace D f,b) := rfl

/-- Canonical physical solution operator. Its correctness holds on the proved open set. -/
def solver (D : Domain) (z : Parameter D) :
    (C(closure D.region,ℝ) × (Fin 3 → ℝ)) →L[ℝ] State D :=
  (operator D z).inverse.comp (input D)

/-- The actual target equation uses Q_q, and its moments use the original M_q. -/
theorem solver_spec (D : Domain) (z : Parameter D)
    (hz : (operator D z).IsInvertible) (f : C(closure D.region,ℝ)) (b : Fin 3 → ℝ) :
    IsJacobiSolution D z.2
      (f+sourceOperator D z.1.val.property z.1.val.val.2 (solver D z (f,b)).2)
      ((solver D z (f,b)).1:C(closure D.region,ℝ)) ∧
    momentsZeroTrace D z.1.val.property z.1.val.val.2 z.1.property
      (solver D z (f,b)).1=b := by
  apply (block_eq_iff D z.1.val.property z.1.val.val.2 z.1.property z.2 f b
    (solver D z (f,b)).1 (solver D z (f,b)).2).mp
  change operator D z ((operator D z).inverse (input D (f,b)))=input D (f,b)
  exact hz.self_apply_inverse _

/-- Uniqueness covers the full state/multiplier pair in the original physical PDE. -/
theorem solver_unique (D : Domain) (z : Parameter D)
    (hz : (operator D z).IsInvertible) (f : C(closure D.region,ℝ)) (b : Fin 3 → ℝ)
    (u : zeroTrace D) (a : Fin 3 → ℝ)
    (hu : IsJacobiSolution D z.2
      (f+sourceOperator D z.1.val.property z.1.val.val.2 a) (u:C(closure D.region,ℝ)))
    (hm : momentsZeroTrace D z.1.val.property z.1.val.val.2 z.1.property u=b) :
    (u,a)=solver D z (f,b) := by
  have hb := (block_eq_iff D z.1.val.property z.1.val.val.2 z.1.property
    z.2 f b u a).mpr ⟨hu,hm⟩
  change operator D z (u,a)=input D (f,b) at hb
  change (u,a)=(operator D z).inverse (input D (f,b))
  rw [←hb]
  exact (hz.inverse_apply_self _).symm

/-- Nonzero prescribed physical moments force a nonzero actual field. -/
theorem solver_state_ne_zero (D : Domain) (z : Parameter D)
    (hz : (operator D z).IsInvertible) (f : C(closure D.region,ℝ))
    (b : Fin 3 → ℝ) (hb : b≠0) : (solver D z (f,b)).1≠0 := by
  intro hu
  have hm := (solver_spec D z hz f b).2
  rw [hu,map_zero] at hm
  exact hb hm.symm

/-- Continuity of the actual ambient inverse at every solvable target. -/
theorem inverse_continuousAt (D : Domain) (z : Parameter D)
    (hz : (operator D z).IsInvertible) :
    ContinuousAt (fun w : Parameter D => (operator D w).inverse) z := by
  obtain ⟨e,he⟩ := hz
  have hi : ContinuousAt (ContinuousLinearMap.inverse (R:=ℝ) (M:=State D))
      (operator D z) := by
    rw [←he,←ContinuousLinearMap.ringInverse_eq_inverse]
    exact NormedRing.inverse_continuousAt e.toUnit
  exact hi.comp (operator_continuous D).continuousAt

/-- Operator-norm continuity is proved in the fixed physical input/output spaces. -/
theorem solver_continuousAt (D : Domain) (z : Parameter D)
    (hz : (operator D z).IsInvertible) : ContinuousAt (solver D) z :=
  ContinuousAt.clm_comp (𝕜:=ℝ) (E:=C(closure D.region,ℝ) × (Fin 3 → ℝ))
    (F:=State D) (G:=State D) (inverse_continuousAt D z hz) continuousAt_const

theorem solver_continuousOn (D : Domain) : ContinuousOn (solver D) (solvable D) :=
  fun z hz => (solver_continuousAt D z hz).continuousWithinAt

/-- A local ambient operator bound; the neighbourhood can depend on the positive reference scale. -/
theorem eventually_solver_bound (D : Domain) (z₀ : Parameter D)
    (h₀ : (operator D z₀).IsInvertible) :
    ∀ᶠ z in 𝓝 z₀, ‖solver D z‖≤‖solver D z₀‖+1 := by
  exact ((solver_continuousAt D z₀ h₀).norm.eventually_lt continuousAt_const
    (lt_add_one _)).mono (fun _ h => h.le)

/-- Every forcing and prescribed moment vector obeys the genuine ambient bound. -/
theorem solver_bound (D : Domain) (z : Parameter D)
    (f : C(closure D.region,ℝ)) (b : Fin 3 → ℝ) :
    ‖(solver D z (f,b)).1‖+‖(solver D z (f,b)).2‖≤
      2*‖solver D z‖*max ‖f‖ ‖b‖ := by
  have h := (solver D z).le_opNorm (f,b)
  rw [Prod.norm_def,Prod.norm_def] at h
  have h₁ := (le_max_left ‖(solver D z (f,b)).1‖ ‖(solver D z (f,b)).2‖).trans h
  have h₂ := (le_max_right ‖(solver D z (f,b)).1‖ ‖(solver D z (f,b)).2‖).trans h
  linarith

end PDELibNextR44.MovingInverse
