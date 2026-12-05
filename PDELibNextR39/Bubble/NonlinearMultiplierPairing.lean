import PDELibNextR38.Bubble.DetunedPDE
import PDELibNextR36.Bubble.AugmentedTestIdentity
import PDELibNextR36.Bubble.MixedInverse

/-!
# Actual nonlinear residual pairings and recovered reduced coefficients

Original private PDELib R39 proofs by OpenAI Codex (contributor pairing_r39).
The reduced vector is the inverse of the actual source/test matrix applied to
three physical weak residual integrals. Its identity with the constructed PDE
multipliers is proved, as is its equality with the original residual moments.
No reduced zero, Robin asymptotic or derivative is assumed or asserted here.
All inherited authors and licenses are retained. Personal research use only.
-/
noncomputable section
open Set Metric MeasureTheory
namespace PDELibNextR39.NonlinearMultiplierPairing
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainContinuousExtension
open PDELibNextR26.JacobiOperator
open PDELibNextR28.BubblePotentialParameters (potential)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR36.DomainJacobiBridge
open PDELibNextR36
open PDELibNextR38

/-- Three actual compact-test residual integrals, not supplied multiplier data. -/
def pairings (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (T σ : ℝ)
    (u : C(closure D.region,ℝ)) : Fin 3 → ℝ := fun i=>
  (∫x,zeroField D u x*MultiplierPairing.defect
    (PDELibNextR28.EnergyJacobi.coefficient δ ξ) (MixedGram.test δ T ξ i) x)-
  (∫x,extend D (DetunedData.source D hδ hd hsep σ u) x*MixedGram.test δ T ξ i x)

/-- The concrete invertible source/test matrix recovers the physical vector. -/
def reduced (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (T σ : ℝ)
    (u : C(closure D.region,ℝ)) : Fin 3 → ℝ :=
  MixedInverse.inverse hδ T ξ (pairings D hδ hd hsep T σ u)

theorem pairings_eq_operator (D : Domain) {δ d T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (hT : 0<T) (σ : ℝ)
    (u : C(closure D.region,ℝ)) (c : Fin 3 → ℝ)
    (hw : IsJacobiSolution D (potential D (δ,ξ))
      (DetunedData.source D hδ hd hsep σ u+sourceOperator D hδ ξ c) u)
    (hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆D.region) :
    pairings D hδ hd hsep T σ u=MixedInverse.operator hδ T ξ c := by
  funext i
  exact (PDELibNextR36.AugmentedTestIdentity.identity hδ hT ξ c
    (zeroField_continuous D hw) (extend D (DetunedData.source D hδ hd hsep σ u)).continuous
    (PDELibNextR36.AugmentedEstimate.actual_augmented_c2 D hδ ξ c hw) hwide i).symm

/-- The integral-defined reduced map is exactly the actual source coefficient. -/
theorem reduced_eq_coefficients (D : Domain) {δ d T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (hT : 0<T) (σ : ℝ)
    (u : C(closure D.region,ℝ)) (c : Fin 3 → ℝ)
    (hw : IsJacobiSolution D (potential D (δ,ξ))
      (DetunedData.source D hδ hd hsep σ u+sourceOperator D hδ ξ c) u)
    (hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆D.region) :
    reduced D hδ hd hsep T σ u=c := by
  rw [reduced,pairings_eq_operator D hδ hd hsep hT σ u c hw hwide,
    MixedInverse.inverse_operator hδ hT]

/-- The compact-test reduction and the original physical residual moments agree. -/
theorem reduced_eq_residual_moments (D : Domain) {δ d T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (hT : 0<T) (σ : ℝ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (u : C(closure D.region,ℝ)) (c : Fin 3 → ℝ)
    (hw : IsJacobiSolution D (potential D (δ,ξ))
      (DetunedData.source D hδ hd hsep σ u+sourceOperator D hδ ξ c) u)
    (hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆D.region) :
    reduced D hδ hd hsep T σ u=
      PDELibNextR29.SmoothAugmentedJacobi.multipliers D hδ ξ hball
        (potential D (δ,ξ)) (DetunedData.source D hδ hd hsep σ u) u := by
  rw [reduced_eq_coefficients D hδ hd hsep hT σ u c hw hwide,
    PDELibNextR29.SmoothAugmentedJacobi.multipliers_eq D hδ ξ hball
      (potential D (δ,ξ)) (DetunedData.source D hδ hd hsep σ u) u c hw]

/-- Vanishing of this genuine reduced vector is precisely the remaining
unaugmented correction equation for a constructed augmented state. -/
theorem reduced_zero_iff_unaugmented (D : Domain) {δ d T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (hT : 0<T) (σ : ℝ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (u : C(closure D.region,ℝ)) (c : Fin 3 → ℝ)
    (hw : IsJacobiSolution D (potential D (δ,ξ))
      (DetunedData.source D hδ hd hsep σ u+sourceOperator D hδ ξ c) u)
    (hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆D.region) :
    reduced D hδ hd hsep T σ u=0 ↔
      IsJacobiSolution D (potential D (δ,ξ)) (DetunedData.source D hδ hd hsep σ u) u := by
  rw [reduced_eq_coefficients D hδ hd hsep hT σ u c hw hwide]
  constructor
  · intro hc
    simpa [hc] using hw
  · intro hu
    exact PDELibNextR29.SmoothAugmentedJacobi.multipliers_unique D hδ ξ hball
      (potential D (δ,ξ)) (DetunedData.source D hδ hd hsep σ u) u c 0 hw
      (by simpa using hu)

/-- The actual total field satisfies the original-domain PDE with the integral
reduced vector as its exact forcing coefficient. -/
theorem total_weak_reduced (D : Domain) {δ d T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (hT : 0<T) (σ : ℝ)
    (u : C(closure D.region,ℝ)) (c : Fin 3 → ℝ)
    (hw : IsJacobiSolution D (potential D (δ,ξ))
      (DetunedData.source D hδ hd hsep σ u+sourceOperator D hδ ξ c) u)
    (hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆D.region) :
    PDELibNextR24.GelfandWeakEquation.WeakOn D.region
      (fun x=>projected D (δ^2) ξ x+zeroField D u x) (DetunedData.load D δ ξ σ)
      (fun x=>-(∑j,reduced D hδ hd hsep T σ u j*
        PDELibNextR29.SmoothBubbleSource.source hδ ξ j x)) := by
  rw [reduced_eq_coefficients D hδ hd hsep hT σ u c hw hwide]
  exact DetunedPDE.total_weak D hδ hd hsep σ u c hw

theorem total_weak_of_reduced_zero (D : Domain) {δ d T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (hT : 0<T) (σ : ℝ)
    (u : C(closure D.region,ℝ)) (c : Fin 3 → ℝ)
    (hw : IsJacobiSolution D (potential D (δ,ξ))
      (DetunedData.source D hδ hd hsep σ u+sourceOperator D hδ ξ c) u)
    (hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆D.region)
    (hz : reduced D hδ hd hsep T σ u=0) :
    PDELibNextR24.GelfandWeakEquation.WeakOn D.region
      (fun x=>projected D (δ^2) ξ x+zeroField D u x) (DetunedData.load D δ ξ σ) (fun _=>0) := by
  simpa [hz] using total_weak_reduced D hδ hd hsep hT σ u c hw hwide

/-- Actual source independence is tested in the nonlinear weak equation itself.
The positive physical matrix, rather than a formal coefficient convention,
forces every multiplier to vanish when both source equations hold. -/
theorem coefficients_zero_of_weak_equations {Ω : Set ℂ} {δ T lam : ℝ}
    {U : ℂ → ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (c : Fin 3 → ℝ)
    (hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆Ω)
    (haug : PDELibNextR24.GelfandWeakEquation.WeakOn Ω U lam
      (fun x=>-(∑j,c j*PDELibNextR29.SmoothBubbleSource.source hδ ξ j x)))
    (hzero : PDELibNextR24.GelfandWeakEquation.WeakOn Ω U lam (fun _=>0)) : c=0 := by
  have hop : MixedInverse.operator hδ T ξ c=0 := by
    funext i
    let φ := MixedGram.test δ T ξ i
    have hφ := MixedGram.test_smooth hδ hT ξ i ⊤
    have hc := MixedGram.test_compact hδ hT ξ i
    have hs := (MixedGram.test_tsupport hδ hT ξ i).trans hwide
    have h1 := haug φ hφ hc hs
    have h0 := hzero φ hφ hc hs
    have hi (j : Fin 3) : Integrable (fun x=>c j*
        (PDELibNextR29.SmoothBubbleSource.source hδ ξ j x*φ x)) :=
      ((PDELibNextR29.SmoothBubbleSource.source_continuous hδ ξ j).mul
        hφ.continuous).integrable_of_hasCompactSupport hc.mul_left |>.const_mul _
    have he : (∫x,-(∑j,c j*PDELibNextR29.SmoothBubbleSource.source hδ ξ j x)*φ x)=
        -(MixedInverse.operator hδ T ξ c i) := by
      simp only [neg_mul,Finset.sum_mul,mul_assoc,integral_neg]
      rw [integral_finsetSum _ (fun j _=>hi j)]
      simp only [integral_const_mul,MixedInverse.operator_apply,MixedGram.matrix,φ,mul_comm]
    rw [he] at h1
    simp only [zero_mul,integral_zero] at h0
    change MixedInverse.operator hδ T ξ c i=0
    linarith
  have H := MixedInverse.inverse_operator hδ hT ξ c
  rw [hop,map_zero] at H
  exact H.symm

/-- Exact remaining finite-dimensional condition for the genuine unaugmented
total Gelfand weak equation on the original domain. No zero is supplied here. -/
theorem total_weak_zero_iff_reduced_zero (D : Domain) {δ d T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (hT : 0<T) (σ : ℝ)
    (u : C(closure D.region,ℝ)) (c : Fin 3 → ℝ)
    (hw : IsJacobiSolution D (potential D (δ,ξ))
      (DetunedData.source D hδ hd hsep σ u+sourceOperator D hδ ξ c) u)
    (hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆D.region) :
    PDELibNextR24.GelfandWeakEquation.WeakOn D.region
      (fun x=>projected D (δ^2) ξ x+zeroField D u x) (DetunedData.load D δ ξ σ) (fun _=>0) ↔
      reduced D hδ hd hsep T σ u=0 := by
  constructor
  · intro hzero
    rw [reduced_eq_coefficients D hδ hd hsep hT σ u c hw hwide]
    exact coefficients_zero_of_weak_equations hδ hT ξ c hwide
      (DetunedPDE.total_weak D hδ hd hsep σ u c hw) hzero
  · exact total_weak_of_reduced_zero D hδ hd hsep hT σ u c hw hwide

end PDELibNextR39.NonlinearMultiplierPairing
