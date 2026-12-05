import PDELibNextR45.Bubble.ContinuousBranch
import PDELibNextR45.Bubble.PhysicalEquation
import PDELibNextR44.Bubble.ReferencePotential
import PDELibNextR44.Bubble.AmbientBlock

/-!
# An actual locally continuous nonlinear Dirichlet correction with moving parameters

Original private PDELib R45 proofs by OpenAI Codex /root. An actual matched-load
nonlinear reference and its proved full tangent inverse supply the hypotheses
of the smooth-operator-data implicit theorem. Pullback uses the original moving
moments, actual projected bubble, physical load and genuine multiplier source.
The resulting nonlinear field and multiplier pair are continuous jointly in
positive scale, interior centre and load, and locally unique near the reference.
No parameter C1 of tent moments, scale-uniform neighbourhood, reduced zero,
unaugmented concentration branch or coupled system branch is asserted.
All inherited authors, sources and licenses retained. Private research only.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR45.PhysicalBranch
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR26.JacobiOperator (IsJacobiSolution)
open PDELibNextR28.BubbleMomentDomain (momentsZeroTrace)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR37.ActualComplementCorrection (field)
open PDELibNextR36.DomainJacobiBridge
open PDELibNextR40R.PhysicalLoadCalculus PDELibNextR40R.PhysicalResponsePDE
open PDELibNextR38.DetunedStability (expMap)
open NonlinearBlock (State)
open PhysicalEquation (Parameter parameter total)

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

/-- The original Gelfand weak PDE and the three original physical moment
constraints. This predicate contains no inverse, branch or solution representation. -/
def IsState (D : Domain) (z : Parameter D) (x : State D) : Prop :=
  PDELibNextR24.GelfandWeakEquation.WeakOn D.region
    (fun y => projected D (z.1.val.val.1^2) z.1.val.val.2 y+
      zeroField D (x.1:C(closure D.region,ℝ)) y) z.2
    (fun y => -(∑j,x.2 j*PDELibNextR29.SmoothBubbleSource.source
      z.1.val.property z.1.val.val.2 j y)) ∧
  momentsZeroTrace D z.1.val.property z.1.val.val.2 z.1.property x.1=0

theorem isState_iff_map (D : Domain) (z : Parameter D) (x : State D) :
    IsState D z x ↔ NonlinearBlock.map D (parameter D z) x=0 :=
  (PhysicalEquation.map_zero_iff D z x).symm

/-- The total field solves the actual nonlinear Poisson/Jacobi weak equation,
with the genuine target source and automatic original zero trace. -/
theorem total_jacobi (D : Domain) (z : Parameter D) (x : State D)
    (hx : IsState D z x) :
    IsJacobiSolution D 0
      (z.2 • expMap D (total D z.1 x.1:C(closure D.region,ℝ))+
        sourceOperator D z.1.val.property z.1.val.val.2 x.2)
      (total D z.1 x.1:C(closure D.region,ℝ)) :=
  PhysicalEquation.total_jacobi_of_map_zero D z x ((isState_iff_map D z x).mp hx)

/-- The actual total field, not only the correction coordinates, is continuous
on every open patch carrying the constructed continuous state/multiplier pair. -/
theorem total_field_continuousOn (D : Domain) (ψ : Parameter D → State D)
    (U : Set (Parameter D)) (hψ : ContinuousOn ψ U) :
    ContinuousOn (fun z => total D z.1 (ψ z).1) U :=
by
  change ContinuousOn ((fun q : PDELibNextR28.BubbleMomentOperatorParameters.AdmissibleParameter D × zeroTrace D => total D q.1 q.2) ∘ (fun z : Parameter D => (z.1,(ψ z).1))) U
  have h₁ : ContinuousOn (fun z : Parameter D => z.1) U :=
    continuous_fst.continuousOn
  have h₂ : ContinuousOn (fun z : Parameter D => (ψ z).1) U := hψ.fst
  exact (PhysicalEquation.total_continuous D).comp_continuousOn (h₁.prodMk h₂)

/-- From geometry alone: actual matched-load nonlinear reference, genuine
open local moving branch, original PDE and moments, and local pair uniqueness.
The positive-scale neighbourhood can depend on its reference point. -/
theorem exists_actual_branch (D : Domain) {ρ : ℝ} (hρ : 0<ρ) :
    ∃ K δ₀ : ℝ, 0<K ∧ 0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ), δ<δ₀ → ball ξ ρ⊆D.region →
      ∃ (_hsep : Separated D ρ ξ)
        (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
        (w : Complement D hδ ξ hball) (c : Fin 3 → ℝ),
        let ℓ₀ := matchingLoad D (δ^2) ξ
        let p₀ : Parameter D := (⟨⟨(δ,ξ),hδ⟩,hball⟩,ℓ₀)
        let x₀ : State D := ((w:zeroTrace D),c)
        ‖w‖+‖c‖≤K*δ ∧ IsState D p₀ x₀ ∧
        ∃ ψ : Parameter D → State D, ψ p₀=x₀ ∧ ContinuousAt ψ p₀ ∧
          ∃ U : Set (Parameter D), IsOpen U ∧ p₀∈U ∧ ContinuousOn ψ U ∧
            (∀ p∈U, 0<p.2 ∧ IsState D p (ψ p)) ∧
            ∀ᶠ z in 𝓝 (p₀,x₀), IsState D z.1 z.2 ↔ ψ z.1=z.2 := by
  obtain ⟨K, _C, δ₀, hK, _hC, hδ₀, H⟩ :=
    PDELibNextR44.ReferencePotential.exists_actual_reference D hρ
  refine ⟨K, δ₀, hK, hδ₀, ?_⟩
  intro δ hδ ξ hsmall hinside
  obtain ⟨hsep, hball, w, c, hℓ, hb, hpde, _hbd, _hz, T, hT⟩ :=
    H δ hδ ξ hsmall hinside
  let ℓ₀ := matchingLoad D (δ^2) ξ
  let p₀ : Parameter D := (⟨⟨(δ,ξ),hδ⟩,hball⟩,ℓ₀)
  let x₀ : State D := ((w:zeroTrace D),c)
  have hs : IsState D p₀ x₀ := ⟨hpde,w.property⟩
  have hzero := (isState_iff_map D p₀ x₀).mp hs
  have hi : (PDELibNextR44.AmbientBlock.block D (parameter D p₀).1.val.property
      (parameter D p₀).1.val.val.2 (parameter D p₀).1.property
      ((parameter D p₀).2.1*expMap D (NonlinearBlock.stateField D x₀))).IsInvertible := by
    change (PDELibNextR44.AmbientBlock.block D hδ ξ hball
      (PhysicalCoefficients.coefficient D (δ,ξ) ℓ₀*expMap D (field D hδ ξ hball w))).IsInvertible
    rw [PhysicalEquation.coefficient_mul_exp_eq D hδ hρ hsep]
    exact ⟨PDELibNextR44.AmbientBlock.equiv D hδ ξ hball _ T hT,
      PDELibNextR44.AmbientBlock.equiv_toContinuousLinearMap D hδ ξ hball _ T hT⟩
  obtain ⟨ψ, hψ₀, hψ, U, hUo, hU₀, hUc, hUs, hunique⟩ :=
    ContinuousBranch.exists_parameterized_branch D (parameter D)
      (PhysicalEquation.parameter_continuous D) p₀ x₀ hzero hi
  refine ⟨hsep,hball,w,c,hb,hs,ψ,hψ₀,hψ,U∩{p | 0<p.2},
    hUo.inter (isOpen_lt continuous_const continuous_snd),⟨hU₀,hℓ⟩,
    hUc.mono inter_subset_left,?_,?_⟩
  · intro p hp
    exact ⟨hp.2,(isState_iff_map D p (ψ p)).mpr (hUs p hp.1)⟩
  · exact hunique.mono (fun z hz => (isState_iff_map D z.1 z.2).trans hz)

end PDELibNextR45.PhysicalBranch
