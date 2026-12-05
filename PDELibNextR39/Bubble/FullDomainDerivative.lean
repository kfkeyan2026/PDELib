import PDELibNextR39.Bubble.DetunedDerivativeFamily
import PDELibNextR39.Bubble.DetunedDerivativePDE
import PDELibNextR39.Bubble.NonlinearMultiplierPairing

/-!
# A differentiated actual Dirichlet family and its integral reduced map

Original private PDELib R39 proofs by OpenAI Codex /root. The nonlinear
correction is constructed on the original three-moment complement. Its load
derivative solves the actual linearized PDE, and the integral-defined reduced
map is differentiable because it locally equals the constructed multipliers.
No exchange of differentiation and integration is assumed. No reduced zero,
Robin expansion, centre/scale derivative or coupled branch is asserted.
Inherited authors and licenses retained. Personal research use only.
-/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace PDELibNextR39.FullDomainDerivative
open PDELibNextR7.MovingProjection
open PDELibNextR26.JacobiOperator (IsJacobiSolution)
open PDELibNextR28.BubblePotentialParameters (potential)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR36.DomainJacobiBridge
open PDELibNextR37.ActualComplementCorrection (field)
open PDELibNextR38
open NonlinearMultiplierPairing
open DetunedDerivativeTools

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- The same actual family satisfies the original augmented PDE and has a
load derivative of both its correction and its physical integral reduction.
All derivatives are at interior loads, at fixed positive scale and centre. -/
theorem exists_uniform_full_derivative_family (D : Domain) {ρ M : ℝ}
    (hρ : 0<ρ) (hM : 0<M) :
    ∃ K L δ₀ : ℝ,0<K ∧ 0<L ∧ 0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ),δ<δ₀ → ball ξ ρ⊆D.region →
      ∃ (hsep : Separated D ρ ξ)
        (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
        (w : ℝ → Complement D hδ ξ hball),
        closedBall ξ ((2*(δ*Real.exp 1))*Real.exp 1)⊆D.region ∧
        let U := fun σ=>field D hδ ξ hball (w σ)
        let c := fun σ=>reduced D hδ hρ hsep 1 σ (U σ)
        (∀ σ : ℝ,|σ|≤M*δ →
          IsJacobiSolution D (potential D (δ,ξ))
            (DetunedData.source D hδ hρ hsep σ (U σ)+sourceOperator D hδ ξ (c σ)) (U σ) ∧
          ‖w σ‖+‖c σ‖≤K*δ ∧
          Continuous (zeroField D (U σ)) ∧
          (∀x∉D.region,zeroField D (U σ) x=0) ∧
          (∀j : Fin 3,(∫x,PDELibNextR28.BubbleMomentModes.weight δ ξ j x*
            zeroField D (U σ) x)=0) ∧
          PDELibNextR24.GelfandWeakEquation.WeakOn D.region
            (fun x=>projected D (δ^2) ξ x+zeroField D (U σ) x) (DetunedData.load D δ ξ σ)
            (fun x=>-(∑j,c σ j*PDELibNextR29.SmoothBubbleSource.source hδ ξ j x)) ∧
          (∀x∈frontier D.region,projected D (δ^2) ξ x+zeroField D (U σ) x=0) ∧
          (PDELibNextR24.GelfandWeakEquation.WeakOn D.region
            (fun x=>projected D (δ^2) ξ x+zeroField D (U σ) x)
            (DetunedData.load D δ ξ σ) (fun _=>0) ↔ c σ=0)) ∧
        (∀ σ τ : ℝ,|σ|≤M*δ → |τ|≤M*δ →
          ‖w σ-w τ‖+‖c σ-c τ‖≤L*|σ-τ|) ∧
        ∀ σ : ℝ,|σ|<M*δ →
          ∃ (v : Complement D hδ ξ hball) (a : Fin 3 → ℝ),
            HasDerivAt w v σ ∧ HasDerivAt c a σ ∧
            (∀x : ℂ,HasDerivAt (fun t=>zeroField D (U t) x)
              (zeroField D (field D hδ ξ hball v) x) σ) ∧
            IsJacobiSolution D (DetunedSourceCalculus.parameterField D hδ hρ hsep σ (U σ))
              (DetunedSourceCalculus.parameterField D hδ hρ hsep σ (U σ)+
                sourceOperator D hδ ξ a) (field D hδ ξ hball v) ∧
            Continuous (zeroField D (field D hδ ξ hball v)) ∧
            (∀x∉D.region,zeroField D (field D hδ ξ hball v) x=0) ∧
            (∀j : Fin 3,(∫x,PDELibNextR28.BubbleMomentModes.weight δ ξ j x*
              zeroField D (field D hδ ξ hball v) x)=0) := by
  obtain ⟨K,L,δD,hK,hL,hδD,H⟩ :=
    DetunedDerivativeFamily.exists_uniform_derivative_family D hρ hM
  let δ₀ := min δD (ρ/(2*Real.exp 1*Real.exp 1))
  have hδ₀ : 0<δ₀ := lt_min hδD (by positivity)
  refine ⟨K,L,δ₀,hK,hL,hδ₀,?_⟩
  intro δ hδ ξ hsmall hinside
  have hsmallD : δ<δD := hsmall.trans_le (min_le_left _ _)
  have hsmallR : δ<ρ/(2*Real.exp 1*Real.exp 1) := hsmall.trans_le (min_le_right _ _)
  have hrad : (2*(δ*Real.exp 1))*Real.exp 1<ρ := by
    have HH := (lt_div_iff₀ (by positivity : 0<2*Real.exp 1*Real.exp 1)).mp hsmallR
    nlinarith
  have hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp 1)⊆D.region :=
    (closedBall_subset_ball hrad).trans hinside
  obtain ⟨hsep,hball,w,b,hb,hlip,hderiv⟩ := H δ hδ ξ hsmallD hinside
  let U := fun σ=>field D hδ ξ hball (w σ)
  have heq (σ : ℝ) (hσ : |σ|≤M*δ) :
      reduced D hδ hρ hsep 1 σ (U σ)=b σ :=
    reduced_eq_coefficients D hδ hρ hsep (by norm_num) σ (U σ) (b σ) (hb σ hσ).1 hwide
  refine ⟨hsep,hball,w,hwide,?_,?_,?_⟩
  · intro σ hσ
    have hw := (hb σ hσ).1
    dsimp only
    refine ⟨?_,?_,zeroField_continuous D hw,?_,?_,?_,?_,?_⟩
    · rw [heq σ hσ]
      exact hw
    · rw [heq σ hσ]
      exact (hb σ hσ).2
    · exact fun x hx=>zeroField_off D hw hx
    · exact zeroField_moments D hδ ξ hball (U σ) (w σ).property
    · exact total_weak_reduced D hδ hρ hsep (by norm_num) σ (U σ) (b σ) hw hwide
    · exact DetunedPDE.total_boundary D hδ hρ hsep σ (U σ) (b σ) hw
    · exact total_weak_zero_iff_reduced_zero D hδ hρ hsep (by norm_num) σ (U σ) (b σ) hw hwide
  · intro σ τ hσ hτ
    dsimp only
    rw [heq σ hσ,heq τ hτ]
    exact hlip σ τ hσ hτ
  · intro σ hσ
    obtain ⟨v,a,hv,ha,hPDE⟩ := hderiv σ hσ
    have hlinear := DetunedDerivativePDE.linearized_of_jacobi D hδ hρ hsep σ
      (U σ) (field D hδ ξ hball v) a hPDE
    refine ⟨v,a,hv,?_,?_,hlinear,zeroField_continuous D hlinear,?_,?_⟩
    · apply ha.congr_of_eventuallyEq
      filter_upwards [admissible_nhds hσ] with t ht
      exact heq t ht
    · intro x
      apply DetunedDerivativePDE.hasDerivAt_zeroField
      simpa only [Function.comp_def,fieldCLM_apply] using
        (fieldCLM D hδ ξ hball).hasFDerivAt.comp_hasDerivAt σ hv
    · exact fun x hx=>zeroField_off D hlinear hx
    · exact zeroField_moments D hδ ξ hball (field D hδ ξ hball v) v.property

end PDELibNextR39.FullDomainDerivative
