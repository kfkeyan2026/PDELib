import PDELibNextR44.Bubble.ReferencePotential
import PDELibNextR44.Bubble.MovingInverse

/-!
# Local moving physical inverses obtained from actual nonlinear reference solutions

Original private PDELib R44 proofs by OpenAI Codex /root. The reference inverse
is derived from the actual geometric nonlinear construction, never postulated.
The target uses its own original moments and its own genuine multiplier source.
Scale, centre and potential vary in a real neighbourhood of each positive-scale
reference. The neighbourhood and its ambient bound may depend on that reference;
no estimate uniform as scale tends to zero, joint nonlinear C1, Robin closure,
unaugmented single-bubble branch or coupled branch is asserted.
Inherited authors and source notices retained. Personal research only.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace PDELibNextR44.PhysicalMovingInverse
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR26.JacobiOperator (IsJacobiSolution)
open PDELibNextR28.BubbleMomentOperatorParameters (AdmissibleParameter)
open PDELibNextR28.BubbleMomentDomain (momentsZeroTrace)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR37.ActualComplementCorrection (field)
open PDELibNextR36.DomainJacobiBridge
open PDELibNextR40R.PhysicalLoadCalculus PDELibNextR40R.PhysicalResponsePDE
open PDELibNextR42.TangentComparison (SolverAt)
open MovingInverse

local instance (D : Domain) : NormedAddCommGroup C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- The reference all-source PDE inverse implies invertibility of the fixed
ambient block; invertibility at moving targets is not assumed. -/
theorem reference_invertible (D : Domain) {δ C : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region)
    (V : C(closure D.region, ℝ))
    (T : C(closure D.region, ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hT : SolverAt D hδ ξ hball V C T) :
    (operator D (⟨⟨(δ, ξ), hδ⟩, hball⟩, V)).IsInvertible := by
  exact ⟨AmbientBlock.equiv D hδ ξ hball V T hT,
    AmbientBlock.equiv_toContinuousLinearMap D hδ ξ hball V T hT⟩

/-- Geometric domain and interior margin alone produce an actual nonlinear
reference, its local moving full-source linear inverse, and a local bound.
Every target equation carries Q_q and M_q; no reference-source defect remains. -/
theorem exists_local_moving_family (D : Domain) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K C δ₀ : ℝ, 0 < K ∧ 0 < C ∧ 0 < δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0 < δ) (ξ : ℂ), δ < δ₀ → ball ξ ρ ⊆ D.region →
      ∃ (hsep : Separated D ρ ξ)
        (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region)
        (w : Complement D hδ ξ hball) (c : Fin 3 → ℝ),
        let ℓ₀ := matchingLoad D (δ ^ 2) ξ
        let U := field D hδ ξ hball w
        let V := ℓ₀ • expTotal D hδ hρ hsep U
        let z₀ : Parameter D := (⟨⟨(δ, ξ), hδ⟩, hball⟩, V)
        0 < ℓ₀ ∧ ‖w‖ + ‖c‖ ≤ K * δ ∧
        PDELibNextR24.GelfandWeakEquation.WeakOn D.region
          (fun x => projected D (δ ^ 2) ξ x + zeroField D U x) ℓ₀
          (fun x => -(∑ j, c j * PDELibNextR29.SmoothBubbleSource.source hδ ξ j x)) ∧
        (∀ x ∈ frontier D.region, projected D (δ ^ 2) ξ x + zeroField D U x = 0) ∧
        (PDELibNextR24.GelfandWeakEquation.WeakOn D.region
          (fun x => projected D (δ ^ 2) ξ x + zeroField D U x) ℓ₀ (fun _ => 0) ↔ c = 0) ∧
        (operator D z₀).IsInvertible ∧ ContinuousAt (solver D) z₀ ∧
        ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝 z₀,
          (operator D z).IsInvertible ∧
          ∀ (f : C(closure D.region, ℝ)) (b : Fin 3 → ℝ),
            IsJacobiSolution D z.2
              (f + sourceOperator D z.1.val.property z.1.val.val.2 (solver D z (f,b)).2)
              ((solver D z (f,b)).1 : C(closure D.region, ℝ)) ∧
            momentsZeroTrace D z.1.val.property z.1.val.val.2 z.1.property
              (solver D z (f,b)).1 = b ∧
            ‖(solver D z (f,b)).1‖ + ‖(solver D z (f,b)).2‖ ≤ B * max ‖f‖ ‖b‖ ∧
            ∀ (u : zeroTrace D) (a : Fin 3 → ℝ),
              IsJacobiSolution D z.2
                (f + sourceOperator D z.1.val.property z.1.val.val.2 a)
                (u : C(closure D.region, ℝ)) →
              momentsZeroTrace D z.1.val.property z.1.val.val.2 z.1.property u = b →
              (u,a) = solver D z (f,b) := by
  obtain ⟨K, C, δ₀, hK, hC, hδ₀, H⟩ := ReferencePotential.exists_actual_reference D hρ
  refine ⟨K, C, δ₀, hK, hC, hδ₀, ?_⟩
  intro δ hδ ξ hsmall hinside
  obtain ⟨hsep, hball, w, c, hℓ, hb, hpde, hbd, hz, T, hT⟩ :=
    H δ hδ ξ hsmall hinside
  let V := matchingLoad D (δ ^ 2) ξ • expTotal D hδ hρ hsep (field D hδ ξ hball w)
  let z₀ : Parameter D := (⟨⟨(δ, ξ), hδ⟩, hball⟩, V)
  have hi : (operator D z₀).IsInvertible := reference_invertible D hδ ξ hball V T hT
  refine ⟨hsep, hball, w, c, hℓ, hb, hpde, hbd, hz, hi,
    solver_continuousAt D z₀ hi, 2 * (‖solver D z₀‖ + 1), by positivity, ?_⟩
  filter_upwards [eventually_invertible D z₀ hi, eventually_solver_bound D z₀ hi] with z hzi hzn
  refine ⟨hzi, ?_⟩
  intro f b
  obtain ⟨hp, hm⟩ := solver_spec D z hzi f b
  refine ⟨hp, hm, ?_, ?_⟩
  · exact (solver_bound D z f b).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hzn (by norm_num))
      (le_trans (norm_nonneg f) (le_max_left _ _)))
  · exact fun u a hu hm => solver_unique D z hzi f b u a hu hm

end PDELibNextR44.PhysicalMovingInverse
