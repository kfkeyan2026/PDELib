import PDELibNextR36.Bubble.UniformComplementSolver
import PDELibNextR54.Bubble.ReducedRemainder

/-!
# The actual nonlinear state compared with the true domain linear response

Original private PDELib R57 proofs by OpenAI Codex (contributor linear_r57).
The continuous linear solver is constructed by the accepted R36 physical
three-moment complement theorem. Its true solution of minus the projected
bare defect retains the domain boundary, moment normalization and all source
coefficients. The nonlinear state differs from this response by the solver
applied to the actual nonlinear increment. No cutoff-width loss is introduced.
This is not a bare-moment expansion, a scale closure or a vanishing-multiplier
branch. Preserve all inherited authors, sources and license notices.
Personal research use only; no external publication or sending.
-/
noncomputable section
open Set Metric
namespace PDELibNextR57.LinearResponse
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR26.JacobiOperator (IsJacobiSolution)
open PDELibNextR28.BubblePotentialParameters (potential)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR36.SourceNorm (sourceNorm)
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR45.PhysicalBranch (IsState)
open PDELibNextR54.ReducedRemainder (bareDefect source increment)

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
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

/-- The original complement and the original three physical source coefficients. -/
abbrev Pair (D : Domain) (p : Parameter D) :=
  Complement D p.1.val.property p.1.val.val.2 p.1.property × (Fin 3→ℝ)

/-- Actual PDE, original weighted bound, and uniqueness for every physical source.
The domain-only existence theorem below constructs this property. -/
def IsSolver (D : Domain) (p : Parameter D) (C : ℝ)
    (S : C(closure D.region,ℝ) →L[ℝ] Pair D p) : Prop :=
  ∀ f : C(closure D.region,ℝ),
    IsJacobiSolution D (potential D p.1.val.val)
      (f+sourceOperator D p.1.val.property p.1.val.val.2 (S f).2)
      (((S f).1:zeroTrace D):C(closure D.region,ℝ)) ∧
    ‖(S f).1‖+‖(S f).2‖≤C*sourceNorm D p.1.val.property p.1.val.val.2 f ∧
    ∀ (u : Complement D p.1.val.property p.1.val.val.2 p.1.property) (c : Fin 3→ℝ),
      IsJacobiSolution D (potential D p.1.val.val)
        (f+sourceOperator D p.1.val.property p.1.val.val.2 c)
        ((u:zeroTrace D):C(closure D.region,ℝ)) → (u,c)=S f

/-- Forget only the zero-moment proof, retaining the actual field and multipliers. -/
def liftPair (D : Domain) (p : Parameter D) (v : Pair D p) : State D :=
  ((v.1:zeroTrace D),v.2)

/-- The true zero-correction linear response on the original bounded domain. -/
def linearState (D : Domain) (p : Parameter D)
    (S : C(closure D.region,ℝ) →L[ℝ] Pair D p) : State D :=
  liftPair D p (S (-bareDefect D p))

/-- The actual nonlinear state's original moment constraint puts it in the
same complement used by the linear solver. -/
def statePair (D : Domain) (p : Parameter D) (x : State D)
    (hx : IsState D p x) : Pair D p := (⟨x.1,hx.2⟩,x.2)

/-- The actual nonlinear physical source splits exactly on the closed domain. -/
theorem source_split (D : Domain) (p : Parameter D) (x : State D) :
    source D p x = -bareDefect D p + increment D p x := by
  simp only [increment]
  abel

/-- Geometry alone constructs the genuine full complement solver and its
scale- and centre-independent weighted estimate. -/
theorem exists_uniform_solver (D : Domain) {ρ : ℝ} (hρ : 0<ρ) :
    ∃ C δS : ℝ, 0<C ∧ 0<δS ∧
      ∀ (p : Parameter D), p.1.val.val.1<δS → ball p.1.val.val.2 ρ⊆D.region →
      ∃ S : C(closure D.region,ℝ) →L[ℝ] Pair D p, IsSolver D p C S := by
  obtain ⟨C,δS,hC,hδS,H⟩ :=
    PDELibNextR36.UniformComplementSolver.exists_uniform_solver_on_complement D hρ
  refine ⟨C,δS,hC,hδS,?_⟩
  intro p hsmall hinside
  exact H p.1.val.val.1 p.1.val.property p.1.val.val.2 hsmall hinside p.1.property

/-- Identification uses the actual PDE and the solver's uniqueness, not a
prescribed representation of the nonlinear correction. -/
theorem identify (D : Domain) (p : Parameter D) {C d : ℝ}
    {S : C(closure D.region,ℝ) →L[ℝ] Pair D p} (hS : IsSolver D p C S)
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2)
    (x : State D) (hℓ : 0<p.2) (hx : IsState D p x) :
    statePair D p x hx = S (source D p x) := by
  apply (hS (source D p x)).2.2 (statePair D p x hx).1 x.2
  have H := PDELibNextR53.SelectedPairing.state_jacobi D p hd hsep x hℓ hx
  rw [← PDELibNextR54.ReducedRemainder.source_eq D p hd hsep x hℓ] at H
  exact H

/-- Exact nonlinear-minus-linear response identity in the actual moment space. -/
theorem difference_pair_eq (D : Domain) (p : Parameter D) {C d : ℝ}
    {S : C(closure D.region,ℝ) →L[ℝ] Pair D p} (hS : IsSolver D p C S)
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2)
    (x : State D) (hℓ : 0<p.2) (hx : IsState D p x) :
    statePair D p x hx - S (-bareDefect D p) = S (increment D p x) := by
  rw [identify D p hS hd hsep x hℓ hx,← map_sub,sub_neg_eq_add]
  rfl

/-- The same exact identity in the original ambient state variables. -/
theorem difference_eq (D : Domain) (p : Parameter D) {C d : ℝ}
    {S : C(closure D.region,ℝ) →L[ℝ] Pair D p} (hS : IsSolver D p C S)
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2)
    (x : State D) (hℓ : 0<p.2) (hx : IsState D p x) :
    x-linearState D p S = liftPair D p (S (increment D p x)) := by
  exact congrArg (liftPair D p) (difference_pair_eq D p hS hd hsep x hℓ hx)

/-- Field and all three actual multipliers have one joint bound controlled by
the nonlinear increment. No test width or cutoff-error term appears. -/
theorem joint_difference_bound (D : Domain) (p : Parameter D) {C d : ℝ}
    {S : C(closure D.region,ℝ) →L[ℝ] Pair D p} (hS : IsSolver D p C S)
    (hd : 0<d) (hsep : Separated D d p.1.val.val.2)
    (x : State D) (hℓ : 0<p.2) (hx : IsState D p x) :
    ‖x.1-(linearState D p S).1‖+‖x.2-(linearState D p S).2‖≤
      C*sourceNorm D p.1.val.property p.1.val.val.2 (increment D p x) := by
  have H := (hS (increment D p x)).2.1
  rw [← difference_pair_eq D p hS hd hsep x hℓ hx] at H
  exact H

/-- The linear approximation solves the actual original Jacobi PDE with the
full negative bare defect, original zero boundary and original moment gauge. -/
theorem linearState_isSolution (D : Domain) (p : Parameter D) {C : ℝ}
    {S : C(closure D.region,ℝ) →L[ℝ] Pair D p} (hS : IsSolver D p C S) :
    IsJacobiSolution D (potential D p.1.val.val)
      (-bareDefect D p+sourceOperator D p.1.val.property p.1.val.val.2
        (linearState D p S).2)
      ((linearState D p S).1:C(closure D.region,ℝ)) :=
  (hS (-bareDefect D p)).1

end PDELibNextR57.LinearResponse
