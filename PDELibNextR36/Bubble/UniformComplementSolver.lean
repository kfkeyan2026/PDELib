import PDELibNextR36.Bubble.UniformComplementFixed
import PDELibNextR36.Bubble.AugmentedEstimate

/-!
# Uniform bounded linear physical three-moment complement solver

Original private PDELib R36 proofs by OpenAI Codex (contributor source_norm_r36).
This theorem discharges projected injectivity using the proved physical PDE
estimate, then applies the actual identity-minus-compact Fredholm alternative.
It constructs the original zero-Dirichlet three-moment solution and all three
actual source coefficients, with a uniform bound in the original cubic source
norm. Centers range over an arbitrary fixed interior margin of the given domain.
This is the planar Liouville augmented linear problem. Vanishing multipliers,
nonlinear correction, reduced closure and systems are not asserted here.
Inherited author/license notices retained. Personal research use only.
-/
noncomputable section
open Set Metric
namespace PDELibNextR36.UniformComplementSolver
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR26.JacobiOperator (IsJacobiSolution)
open PDELibNextR28.BubbleMomentDomain (moments)
open PDELibNextR28.BubblePotentialParameters (potential)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open SourceNorm

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- On the actual complete moment complement there is a genuine bounded linear
solution operator for every sufficiently concentrated bubble. Its state and
multiplier bounds use one domain/margin-dependent constant, independent of
scale, center and the arbitrary continuous physical right-hand side. -/
theorem exists_uniform_solver_on_complement (D : Domain) {r : ℝ} (hr : 0<r) :
    ∃ C δ₀ : ℝ, 0<C ∧ 0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ), δ<δ₀ → ball ξ r⊆D.region →
      ∀ (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region),
      ∃ S : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ),
      ∀ f : C(closure D.region,ℝ),
        IsJacobiSolution D (potential D (δ,ξ)) (f+sourceOperator D hδ ξ (S f).2)
          (((S f).1:zeroTrace D):C(closure D.region,ℝ)) ∧
        ‖(S f).1‖+‖(S f).2‖≤C*sourceNorm D hδ ξ f ∧
        ∀ (u : Complement D hδ ξ hball) (c : Fin 3 → ℝ),
          IsJacobiSolution D (potential D (δ,ξ)) (f+sourceOperator D hδ ξ c)
            ((u:zeroTrace D):C(closure D.region,ℝ)) → (u,c)=S f := by
  obtain ⟨C,δA,hC,hδA,hA⟩ := AugmentedEstimate.uniform_apriori D hr
  obtain ⟨δI,hδI,hI⟩ := AugmentedEstimate.projected_injective D hr
  refine ⟨C,min δA δI,hC,lt_min hδA hδI,?_⟩
  intro δ hδ ξ hsmall hinside hball
  have hi := hI δ hδ ξ (hsmall.trans_le (min_le_right _ _)) hinside hball
  let S := UniformComplementFixed.solutionOperator D hδ ξ hball (potential D (δ,ξ)) hi
  refine ⟨S,?_⟩
  intro f
  have hs := UniformComplementFixed.solutionOperator_isSolution D hδ ξ hball
    (potential D (δ,ξ)) f hi
  refine ⟨hs,?_,?_⟩
  · exact hA δ hδ ξ (hsmall.trans_le (min_le_left _ _)) hinside hball f
      (((S f).1:zeroTrace D):C(closure D.region,ℝ)) (S f).2 (S f).1.property hs
  · intro u c hu
    exact UniformComplementFixed.identify D hδ ξ hball (potential D (δ,ξ)) f hi u c hu

/-- Complete small-scale statement: the physical source support lies inside the
domain as a proved consequence of the center margin and scale threshold. No
separate support placement, injectivity or inverse estimate is assumed. -/
theorem exists_uniform_solver (D : Domain) {r : ℝ} (hr : 0<r) :
    ∃ C δ₀ : ℝ, 0<C ∧ 0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ), δ<δ₀ → ball ξ r⊆D.region →
      ∃ (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
        (S : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ)),
      ∀ f : C(closure D.region,ℝ),
        IsJacobiSolution D (potential D (δ,ξ)) (f+sourceOperator D hδ ξ (S f).2)
          (((S f).1:zeroTrace D):C(closure D.region,ℝ)) ∧
        ‖(S f).1‖+‖(S f).2‖≤C*sourceNorm D hδ ξ f ∧
        ∀ (u : Complement D hδ ξ hball) (c : Fin 3 → ℝ),
          IsJacobiSolution D (potential D (δ,ξ)) (f+sourceOperator D hδ ξ c)
            ((u:zeroTrace D):C(closure D.region,ℝ)) → (u,c)=S f := by
  obtain ⟨C,δA,hC,hδA,hA⟩ := exists_uniform_solver_on_complement D hr
  refine ⟨C,min δA (r/(2*Real.exp 1)),hC,lt_min hδA (by positivity),?_⟩
  intro δ hδ ξ hsmall hinside
  have hrad : 2*(δ*Real.exp 1)<r := by
    have H := (lt_div_iff₀ (by positivity : 0<2*Real.exp 1)).mp
      (hsmall.trans_le (min_le_right _ _))
    nlinarith
  have hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region :=
    (closedBall_subset_ball hrad).trans hinside
  exact ⟨hball,hA δ hδ ξ (hsmall.trans_le (min_le_left _ _)) hinside hball⟩

end PDELibNextR36.UniformComplementSolver
