import PDELibNextR41.Bubble.PhysicalTangentFamily
import PDELibNextR42.Bubble.TangentComparison

/-!
# A geometric reference at the actual corrected matching-load solution

Original private PDELib R44 proofs by OpenAI Codex /root. This selects the
matching physical load from the accepted R41 nonlinear family and retains its
actual weak PDE, boundary, correction estimate, and all-source tangent inverse.
No inverse or solution is an input to the geometric existence theorem. The
three real multipliers remain; no reduced zero or concentration branch is claimed.
Inherited PDELib/Mathlib and upstream authors and notices retained. Private use.
-/
noncomputable section
open Set Metric
namespace PDELibNextR44.ReferencePotential
open PDELibNextR7.MovingProjection
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR37.ActualComplementCorrection (field)
open PDELibNextR36.DomainJacobiBridge
open PDELibNextR40R.PhysicalLoadCalculus PDELibNextR40R.PhysicalResponsePDE
open PDELibNextR42.TangentComparison (SolverAt)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- The reference is an actual augmented nonlinear Dirichlet solution, selected
at matchingLoad. Its linearized potential and full tangent inverse are outputs. -/
theorem exists_actual_reference (D : Domain) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K C δ₀ : ℝ, 0 < K ∧ 0 < C ∧ 0 < δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0 < δ) (ξ : ℂ), δ < δ₀ → ball ξ ρ ⊆ D.region →
      ∃ (hsep : Separated D ρ ξ)
        (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region)
        (w : Complement D hδ ξ hball) (c : Fin 3 → ℝ),
        let ℓ₀ := matchingLoad D (δ ^ 2) ξ
        let U := field D hδ ξ hball w
        let V := ℓ₀ • expTotal D hδ hρ hsep U
        0 < ℓ₀ ∧ ‖w‖ + ‖c‖ ≤ K * δ ∧
        PDELibNextR24.GelfandWeakEquation.WeakOn D.region
          (fun x => projected D (δ ^ 2) ξ x + zeroField D U x) ℓ₀
          (fun x => -(∑ j, c j * PDELibNextR29.SmoothBubbleSource.source hδ ξ j x)) ∧
        (∀ x ∈ frontier D.region, projected D (δ ^ 2) ξ x + zeroField D U x = 0) ∧
        (PDELibNextR24.GelfandWeakEquation.WeakOn D.region
          (fun x => projected D (δ ^ 2) ξ x + zeroField D U x) ℓ₀ (fun _ => 0) ↔ c = 0) ∧
        ∃ T : C(closure D.region, ℝ) →L[ℝ]
          Complement D hδ ξ hball × (Fin 3 → ℝ), SolverAt D hδ ξ hball V C T := by
  obtain ⟨K, _L, C, δ₀, hK, _hL, hC, hδ₀, H⟩ :=
    PDELibNextR41.PhysicalTangentFamily.exists_uniform_tangent_family D hρ
      (M := 1) (by norm_num)
  refine ⟨K, C, δ₀, hK, hC, hδ₀, ?_⟩
  intro δ hδ ξ hsmall hinside
  obtain ⟨hsep, hball, W, HW⟩ := H δ hδ ξ hsmall hinside
  let ℓ₀ := matchingLoad D (δ ^ 2) ξ
  have hℓ₀ : 0 < ℓ₀ := matchingLoad_positive (sq_pos_of_pos hδ) D ξ
  have hlo : ℓ₀ * Real.exp (-(1 * δ)) < ℓ₀ := by
    calc
      _ < ℓ₀ * Real.exp 0 := mul_lt_mul_of_pos_left
        (Real.exp_lt_exp.mpr (by linarith)) hℓ₀
      _ = ℓ₀ := by simp
  have hhi : ℓ₀ < ℓ₀ * Real.exp (1 * δ) := by
    calc
      _ = ℓ₀ * Real.exp 0 := by simp
      _ < _ := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hℓ₀
  obtain ⟨hp, hb, _hc, _ho, _hm, hpde, hbd, hz, T, hT, _v, _a, _heq,
    _hd, _hcd, _hvb, _hlin, _hpt, _hvc, _hvo, _hvm⟩ := HW ℓ₀ hlo hhi
  exact ⟨hsep, hball, W ℓ₀, _, hp, hb, hpde, hbd, hz, T, hT⟩

end PDELibNextR44.ReferencePotential
