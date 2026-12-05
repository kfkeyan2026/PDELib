import PDELibNextR41.Bubble.UniformTangentSolver
import PDELibNextR40R.Bubble.PhysicalLoadFamily

/-!
# The actual physical-load family with its full tangent solution operator

Original private PDELib R41 proofs by OpenAI Codex /root. This composes the
accepted R40R actual PDE family with the newly proved geometric tangent inverse.
Every continuous physical source is allowed. The existing load derivative is
identified with the inverse acting on exp(P+w), by actual PDE uniqueness.
No Robin expansion, simultaneous multiplier zero or concentration branch is
assumed or asserted. All inherited authors and licenses retained. Private only.
-/
noncomputable section
open Set Metric MeasureTheory
namespace PDELibNextR41.PhysicalTangentFamily
open PDELibNextR7.MovingProjection
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR37.ActualComplementCorrection (field)
open PDELibNextR36.DomainJacobiBridge
open PDELibNextR26.JacobiOperator (IsJacobiSolution)
open PDELibNextR39.NonlinearMultiplierPairing (reduced)
open PDELibNextR40R.PhysicalLoadCalculus PDELibNextR40R.PhysicalResponsePDE

local instance (D : Domain) : NormedAddCommGroup C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- The original domain and positive margin/window determine the family and
its uniformly bounded tangent inverse. All analytic estimates are conclusions.
The same actual integral reduced map and physical-load derivative are retained. -/
theorem exists_uniform_tangent_family (D : Domain) {ρ M : ℝ}
    (hρ : 0 < ρ) (hM : 0 < M) :
    ∃ K L C δ₀ : ℝ, 0 < K ∧ 0 < L ∧ 0 < C ∧ 0 < δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0 < δ) (ξ : ℂ), δ < δ₀ → ball ξ ρ ⊆ D.region →
      ∃ (hsep : Separated D ρ ξ)
        (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region)
        (W : ℝ → Complement D hδ ξ hball),
        let ℓ₀ := matchingLoad D (δ ^ 2) ξ
        let U := fun ℓ => field D hδ ξ hball (W ℓ)
        let c := fun ℓ => reduced D hδ hρ hsep 1 (logLoad ℓ₀ ℓ) (U ℓ)
        ∀ ℓ : ℝ, ℓ₀ * Real.exp (- (M * δ)) < ℓ → ℓ < ℓ₀ * Real.exp (M * δ) →
          0 < ℓ ∧
          ‖W ℓ‖ + ‖c ℓ‖ ≤ K * δ ∧
          Continuous (zeroField D (U ℓ)) ∧
          (∀ x ∉ D.region, zeroField D (U ℓ) x = 0) ∧
          (∀ j : Fin 3, (∫ x, PDELibNextR28.BubbleMomentModes.weight δ ξ j x *
            zeroField D (U ℓ) x) = 0) ∧
          PDELibNextR24.GelfandWeakEquation.WeakOn D.region
            (fun x => projected D (δ ^ 2) ξ x + zeroField D (U ℓ) x) ℓ
            (fun x => -(∑ j, c ℓ j * PDELibNextR29.SmoothBubbleSource.source hδ ξ j x)) ∧
          (∀ x ∈ frontier D.region, projected D (δ ^ 2) ξ x + zeroField D (U ℓ) x = 0) ∧
          (PDELibNextR24.GelfandWeakEquation.WeakOn D.region
            (fun x => projected D (δ ^ 2) ξ x + zeroField D (U ℓ) x) ℓ
            (fun _ => 0) ↔ c ℓ = 0) ∧
          ∃ T : C(closure D.region, ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ),
            (∀ f : C(closure D.region, ℝ),
              IsJacobiSolution D (ℓ • expTotal D hδ hρ hsep (U ℓ))
                (f + sourceOperator D hδ ξ (T f).2) (field D hδ ξ hball (T f).1) ∧
              ‖(T f).1‖ + ‖(T f).2‖ ≤ C * PDELibNextR36.SourceNorm.sourceNorm D hδ ξ f ∧
              ∀ (z : Complement D hδ ξ hball) (b : Fin 3 → ℝ),
                IsJacobiSolution D (ℓ • expTotal D hδ hρ hsep (U ℓ))
                  (f + sourceOperator D hδ ξ b) (field D hδ ξ hball z) → (z, b) = T f) ∧
          ∃ (v : Complement D hδ ξ hball) (a : Fin 3 → ℝ),
            (v, a) = T (expTotal D hδ hρ hsep (U ℓ)) ∧
            HasDerivAt W v ℓ ∧ HasDerivAt c a ℓ ∧
            ℓ * (‖v‖ + ‖a‖) ≤ L ∧
            IsJacobiSolution D (ℓ • expTotal D hδ hρ hsep (U ℓ))
              (expTotal D hδ hρ hsep (U ℓ) + sourceOperator D hδ ξ a)
              (field D hδ ξ hball v) ∧
            (∀ x : ℂ, HasDerivAt (fun t => zeroField D (U t) x)
              (zeroField D (field D hδ ξ hball v) x) ℓ) ∧
            Continuous (zeroField D (field D hδ ξ hball v)) ∧
            (∀ x ∉ D.region, zeroField D (field D hδ ξ hball v) x = 0) ∧
            (∀ j : Fin 3, (∫ x, PDELibNextR28.BubbleMomentModes.weight δ ξ j x *
              zeroField D (field D hδ ξ hball v) x) = 0) := by
  obtain ⟨K, L, δF, hK, hL, hδF, HF⟩ :=
    PDELibNextR40R.PhysicalLoadFamily.exists_uniform_physical_load_family D hρ hM
  obtain ⟨C, δT, hC, hδT, HT⟩ := UniformTangentSolver.exists_uniform_solver D hρ hK hM.le
  refine ⟨K, L, C, min δF δT, hK, hL, hC, lt_min hδF hδT, ?_⟩
  intro δ hδ ξ hsmall hinside
  obtain ⟨hsep, hball, W, H⟩ := HF δ hδ ξ (hsmall.trans_le (min_le_left _ _)) hinside
  refine ⟨hsep, hball, W, ?_⟩
  dsimp only at H ⊢
  intro ℓ hlo hhi
  obtain ⟨hℓ, hn, hc, ho, hm, hpde, hbd, hz, v, a, hv, ha, hb, hlin,
    hpoint, hvc, hvo, hvm⟩ := H ℓ hlo hhi
  let ℓ₀ := matchingLoad D (δ ^ 2) ξ
  have hℓ₀ : 0 < ℓ₀ := matchingLoad_positive (sq_pos_of_pos hδ) D ξ
  have hσ : |logLoad ℓ₀ ℓ| < M * δ := (abs_logLoad_lt_iff hℓ₀ hℓ _).mpr ⟨hlo, hhi⟩
  have hw : ‖W ℓ‖ ≤ K * δ := (le_add_of_nonneg_right (norm_nonneg _)).trans hn
  obtain ⟨T, hT⟩ := HT δ hδ ξ (hsmall.trans_le (min_le_right _ _)) hinside
    hsep hball (logLoad ℓ₀ ℓ) hσ.le (W ℓ) hw
  have heq : PDELibNextR38.DetunedData.load D δ ξ (logLoad ℓ₀ ℓ) = ℓ := load_logLoad hℓ₀ hℓ
  simp only [parameterField_eq, heq] at hT
  refine ⟨hℓ, hn, hc, ho, hm, hpde, hbd, hz, T, hT, v, a, ?_, hv, ha, hb,
    hlin, hpoint, hvc, hvo, hvm⟩
  exact (hT _).2.2 v a hlin

end PDELibNextR41.PhysicalTangentFamily
