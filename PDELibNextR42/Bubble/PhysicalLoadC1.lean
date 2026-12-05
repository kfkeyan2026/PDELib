import PDELibNextR42.Bubble.TangentContinuity
import PDELibNextR41.Bubble.PhysicalTangentFamily

/-!
# C1 regularity of the actual physical-load family

Original private PDELib R42 proofs by OpenAI Codex /root. The actual R41
augmented family is retained. The full inverse varies continuously in operator
norm on the physical-load open interval at fixed positive scale and centre.
Its action on the actual exponential source identifies the continuous physical
state and multiplier derivatives, hence C1 regularity of the actual family.
There is no Robin closure or reduced-zero existence assertion. All inherited
PDELib and Mathlib authors/licenses retained; personal research only.
-/
noncomputable section
open Set Metric MeasureTheory
namespace PDELibNextR42.PhysicalLoadC1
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

theorem exists_uniform_c1_family (D : Domain) {ρ M : ℝ}
    (hρ : 0 < ρ) (hM : 0 < M) :
    ∃ K L C δ₀ : ℝ, 0 < K ∧ 0 < L ∧ 0 < C ∧ 0 < δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0 < δ) (ξ : ℂ), δ < δ₀ → ball ξ ρ ⊆ D.region →
      ∃ (hsep : Separated D ρ ξ)
        (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region)
        (W : ℝ → Complement D hδ ξ hball)
        (T : ℝ → (C(closure D.region, ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))),
        let ℓ₀ := matchingLoad D (δ ^ 2) ξ
        let U := fun ℓ => field D hδ ξ hball (W ℓ)
        let c := fun ℓ => reduced D hδ hρ hsep 1 (logLoad ℓ₀ ℓ) (U ℓ)
        let I := Ioo (ℓ₀ * Real.exp (-(M * δ))) (ℓ₀ * Real.exp (M * δ))
        ContinuousOn T I ∧ ContDiffOn ℝ 1 W I ∧ ContDiffOn ℝ 1 c I ∧
        ContinuousOn (deriv W) I ∧ ContinuousOn (deriv c) I ∧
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
            (∀ f : C(closure D.region, ℝ),
              IsJacobiSolution D (ℓ • expTotal D hδ hρ hsep (U ℓ))
                (f + sourceOperator D hδ ξ (T ℓ f).2) (field D hδ ξ hball (T ℓ f).1) ∧
              ‖(T ℓ f).1‖ + ‖(T ℓ f).2‖ ≤ C * PDELibNextR36.SourceNorm.sourceNorm D hδ ξ f ∧
              ∀ (z : Complement D hδ ξ hball) (b : Fin 3 → ℝ),
                IsJacobiSolution D (ℓ • expTotal D hδ hρ hsep (U ℓ))
                  (f + sourceOperator D hδ ξ b) (field D hδ ξ hball z) → (z, b) = T ℓ f) ∧
          ∃ (v : Complement D hδ ξ hball) (a : Fin 3 → ℝ),
            (v, a) = T ℓ (expTotal D hδ hρ hsep (U ℓ)) ∧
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
  classical
  obtain ⟨K, L, C, δ₀, hK, hL, hC, hδ₀, HF⟩ :=
    PDELibNextR41.PhysicalTangentFamily.exists_uniform_tangent_family D hρ hM
  refine ⟨K, L, C, δ₀, hK, hL, hC, hδ₀, ?_⟩
  intro δ hδ ξ hsmall hinside
  obtain ⟨hsep, hball, W, H⟩ := HF δ hδ ξ hsmall hinside
  dsimp only at H
  let ℓ₀ := matchingLoad D (δ ^ 2) ξ
  let I := Ioo (ℓ₀ * Real.exp (-(M * δ))) (ℓ₀ * Real.exp (M * δ))
  let U := fun ℓ => field D hδ ξ hball (W ℓ)
  let c := fun ℓ => reduced D hδ hρ hsep 1 (logLoad ℓ₀ ℓ) (U ℓ)
  let g := fun ℓ => expTotal D hδ hρ hsep (U ℓ)
  let V := fun ℓ => ℓ • g ℓ
  have hs (ℓ : ℝ) (hℓ : ℓ ∈ I) :
      ∃ T : C(closure D.region, ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ),
        TangentComparison.SolverAt D hδ ξ hball (V ℓ) C T := by
    obtain ⟨_, _, _, _, _, _, _, _, T, hT, _⟩ := H ℓ hℓ.1 hℓ.2
    exact ⟨T, hT⟩
  let T := fun ℓ => if hℓ : ℓ ∈ I then Classical.choose (hs ℓ hℓ) else 0
  have hT (ℓ : ℝ) (hℓ : ℓ ∈ I) :
      TangentComparison.SolverAt D hδ ξ hball (V ℓ) C (T ℓ) := by
    simp only [T, dite_eq_left hℓ]
    exact Classical.choose_spec (hs ℓ hℓ)
  have hd (ℓ : ℝ) (hℓ : ℓ ∈ I) :
      HasDerivAt W (deriv W ℓ) ℓ ∧ HasDerivAt c (deriv c ℓ) ℓ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, v, a, _, hv, ha, _⟩ := H ℓ hℓ.1 hℓ.2
    have ha' : HasDerivAt c a ℓ := ha
    exact ⟨by simpa only [hv.deriv] using hv, by simpa only [ha'.deriv] using ha'⟩
  have hW : ContinuousOn W I := fun ℓ hℓ => (hd ℓ hℓ).1.continuousAt.continuousWithinAt
  have hg : ContinuousOn g I := SourceContinuity.continuousOn_expTotal_field D hδ hρ hsep hball hW
  have hV : ContinuousOn V I := SourceContinuity.continuousOn_physicalPotential D hδ hρ hsep hball hW
  have hTc : ContinuousOn T I := TangentContinuity.continuousOn_solver D hδ ξ hball hC.le V T hV hT
  have he (ℓ : ℝ) (hℓ : ℓ ∈ I) : (deriv W ℓ, deriv c ℓ) = T ℓ (g ℓ) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, v, a, _, hv, ha, _, hpde, _⟩ := H ℓ hℓ.1 hℓ.2
    rw [hv.deriv, ha.deriv]
    exact (hT ℓ hℓ _).2.2 v a hpde
  have hresp : ContinuousOn (fun ℓ => T ℓ (g ℓ)) I := hTc.clm_apply hg
  have hdW : ContinuousOn (deriv W) I := hresp.fst.congr (fun ℓ hℓ => congrArg Prod.fst (he ℓ hℓ))
  have hdc : ContinuousOn (deriv c) I := hresp.snd.congr (fun ℓ hℓ => congrArg Prod.snd (he ℓ hℓ))
  have hCW : ContDiffOn ℝ 1 W I := TangentContinuity.contDiffOn_one_of_hasDerivAt isOpen_Ioo
    (fun ℓ hℓ => (hd ℓ hℓ).1) hdW
  have hCc : ContDiffOn ℝ 1 c I := TangentContinuity.contDiffOn_one_of_hasDerivAt isOpen_Ioo
    (fun ℓ hℓ => (hd ℓ hℓ).2) hdc
  refine ⟨hsep, hball, W, T, hTc, hCW, hCc, hdW, hdc, ?_⟩
  intro ℓ hlo hhi
  obtain ⟨hℓ, hn, hc, ho, hm, hpde, hbd, hz, _, _, v, a, _, hv, ha, hb, hlin,
    hpoint, hvc, hvo, hvm⟩ := H ℓ hlo hhi
  have hmI : ℓ ∈ I := ⟨hlo, hhi⟩
  refine ⟨hℓ, hn, hc, ho, hm, hpde, hbd, hz, hT ℓ hmI, v, a, ?_, hv, ha, hb,
    hlin, hpoint, hvc, hvo, hvm⟩
  exact (hT ℓ hmI _).2.2 v a hlin

end PDELibNextR42.PhysicalLoadC1
