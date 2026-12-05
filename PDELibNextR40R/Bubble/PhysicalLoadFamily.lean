import PDELibNextR40R.Bubble.PhysicalLoadCalculus
import PDELibNextR40R.Bubble.JointResponseBound
import PDELibNextR40R.Bubble.PhysicalResponsePDE
import PDELibNextR39.Bubble.FullDomainDerivative

/-!
# The actual augmented Dirichlet family in its physical load coordinate

Original private PDELib R40R proofs by OpenAI Codex /root.
This is a new recovery increment from the byte-verified R39 release. It is not
the lost R40 archive. The existing genuine PDE family is reparameterized by
its positive physical load. Its actual state and integral reduced vector have
derivatives bounded jointly by L / load, with L uniform over the stated
interior centres and small scales. The load interval depends on that centre
and scale. No C1, Robin expansion, reduced zero or concentration branch is
asserted. All inherited authors/licenses retained; personal research only.
-/
noncomputable section
open Set Metric MeasureTheory
namespace PDELibNextR40R.PhysicalLoadFamily
open PDELibNextR7.MovingProjection
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR37.ActualComplementCorrection (field)
open PDELibNextR36.DomainJacobiBridge
open PDELibNextR26.JacobiOperator (IsJacobiSolution)
open PDELibNextR39.NonlinearMultiplierPairing (reduced)
open PhysicalLoadCalculus PhysicalResponsePDE

local instance (D : Domain) : NormedAddCommGroup C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- A genuine physical-load family. The final hypotheses are domain geometry,
positive scale, centre separation and an explicit multiplicative load band;
no target inverse, derivative estimate or PDE solution is assumed. -/
theorem exists_uniform_physical_load_family (D : Domain) {ρ M : ℝ}
    (hρ : 0 < ρ) (hM : 0 < M) :
    ∃ K L δ₀ : ℝ, 0 < K ∧ 0 < L ∧ 0 < δ₀ ∧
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
          ∃ (v : Complement D hδ ξ hball) (a : Fin 3 → ℝ),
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
  obtain ⟨K, L, δ₀, hK, hL, hδ₀, H⟩ :=
    PDELibNextR39.FullDomainDerivative.exists_uniform_full_derivative_family D hρ hM
  refine ⟨K, L, δ₀, hK, hL, hδ₀, ?_⟩
  intro δ hδ ξ hsmall hinside
  obtain ⟨hsep, hball, w, _hwide, hb, hlip, hd⟩ := H δ hδ ξ hsmall hinside
  let ℓ₀ := matchingLoad D (δ ^ 2) ξ
  have hℓ₀ : 0 < ℓ₀ := matchingLoad_positive (sq_pos_of_pos hδ) D ξ
  let U₀ := fun σ => field D hδ ξ hball (w σ)
  let c₀ := fun σ => reduced D hδ hρ hsep 1 σ (U₀ σ)
  let W := fun ℓ => w (logLoad ℓ₀ ℓ)
  refine ⟨hsep, hball, W, ?_⟩
  dsimp only
  intro ℓ hlo hhi
  have hℓ : 0 < ℓ := (mul_pos hℓ₀ (Real.exp_pos _)).trans hlo
  let σ := logLoad ℓ₀ ℓ
  have hσ : |σ| < M * δ := (abs_logLoad_lt_iff hℓ₀ hℓ _).mpr ⟨hlo, hhi⟩
  have heq : PDELibNextR38.DetunedData.load D δ ξ σ = ℓ := load_logLoad hℓ₀ hℓ
  obtain ⟨_hjac, hnorm, hcont, hoff, hmom, hpde, hbd, hzero⟩ := hb σ hσ.le
  obtain ⟨v, a, hv, ha, _hpoint, hlin, _hvc, _hvo, _hvm⟩ := hd σ hσ
  have hresponse : ‖v‖ + ‖a‖ ≤ L :=
    JointResponseBound.norm_add_le_of_closed_interval hv ha hσ hlip
  have hV : HasDerivAt W ((1 / ℓ) • v) ℓ := hasDerivAt_reparam hℓ₀ hℓ hv
  have hA : HasDerivAt (fun t => c₀ (logLoad ℓ₀ t)) ((1 / ℓ) • a) ℓ :=
    hasDerivAt_reparam hℓ₀ hℓ ha
  simp only [parameterField_eq, heq] at hlin
  have hphysical := physical_response D hδ ξ hℓ
    (expTotal D hδ hρ hsep (U₀ σ)) (field D hδ ξ hball v) a hlin
  have hscaled : ℓ * (‖(1 / ℓ) • v‖ + ‖(1 / ℓ) • a‖) ≤ L := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hℓ)]
    calc
      _ = ‖v‖ + ‖a‖ := by field_simp
      _ ≤ L := hresponse
  refine ⟨hℓ, hnorm, hcont, hoff, hmom, ?_, hbd, ?_,
    (1 / ℓ) • v, (1 / ℓ) • a, hV, hA, hscaled, hphysical, ?_,
    zeroField_continuous D hphysical, ?_, ?_⟩
  · simpa only [heq] using hpde
  · simpa only [heq] using hzero
  · intro x
    apply PDELibNextR39.DetunedDerivativePDE.hasDerivAt_zeroField
    simpa only [Function.comp_def, PDELibNextR39.DetunedDerivativeTools.fieldCLM_apply] using
      (PDELibNextR39.DetunedDerivativeTools.fieldCLM D hδ ξ hball).hasFDerivAt.comp_hasDerivAt ℓ hV
  · exact fun x hx => zeroField_off D hphysical hx
  · exact zeroField_moments D hδ ξ hball (field D hδ ξ hball ((1 / ℓ) • v))
      ((1 / ℓ) • v).property

end PDELibNextR40R.PhysicalLoadFamily
