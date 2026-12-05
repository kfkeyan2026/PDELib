import PDELibNextR39.Bubble.NonlinearMultiplierPairing
import PDELibNextR38.Bubble.DetunedCorrectionFamily

/-!
# A constructed family with its actual integral-defined reduced map

Original private PDELib R39 proofs by OpenAI Codex (contributor pairing_r39).
The original-domain nonlinear correction is constructed first; the three
reduced coefficients are then its exact compact-test residual integrals acted
on by the proved physical matrix inverse. Small-scale geometry proves support
containment of all tests. No zero, Robin expansion or reduced derivative is
assumed. Inherited authors/licenses retained. Personal research use only.
-/
noncomputable section
open Set Metric MeasureTheory
namespace PDELibNextR39.NonlinearReducedFamily
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR26.JacobiOperator (IsJacobiSolution)
open PDELibNextR28.BubblePotentialParameters (potential)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR36.DomainJacobiBridge
open PDELibNextR37.ActualComplementCorrection (field)
open PDELibNextR38
open NonlinearMultiplierPairing

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- One actual correction family has a concrete integral reduced map, the
original-domain augmented PDE, and a precise zero criterion. Finding a zero
is a remaining mathematical obligation, not a premise used for construction. -/
theorem exists_uniform_reduced_family (D : Domain) {ρ M : ℝ} (hρ : 0<ρ) (hM : 0≤M) :
    ∃ K L δ₀ : ℝ,0<K ∧ 0<L ∧ 0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ),δ<δ₀ → ball ξ ρ⊆D.region →
      ∃ (hsep : Separated D ρ ξ)
        (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
        (w : {σ : ℝ // |σ|≤M*δ} → Complement D hδ ξ hball),
        closedBall ξ ((2*(δ*Real.exp 1))*Real.exp 1)⊆D.region ∧
        let U := fun σ=>field D hδ ξ hball (w σ)
        let c := fun σ=>reduced D hδ hρ hsep 1 σ.val (U σ)
        (∀ σ,
          IsJacobiSolution D (potential D (δ,ξ))
            (DetunedData.source D hδ hρ hsep σ.val (U σ)+sourceOperator D hδ ξ (c σ)) (U σ) ∧
          ‖w σ‖+‖c σ‖≤K*δ ∧
          Continuous (zeroField D (U σ)) ∧
          (∀x∉D.region,zeroField D (U σ) x=0) ∧
          (∀j : Fin 3,(∫x,PDELibNextR28.BubbleMomentModes.weight δ ξ j x*
            zeroField D (U σ) x)=0) ∧
          PDELibNextR24.GelfandWeakEquation.WeakOn D.region
            (fun x=>projected D (δ^2) ξ x+zeroField D (U σ) x) (DetunedData.load D δ ξ σ.val)
            (fun x=>-(∑j,c σ j*PDELibNextR29.SmoothBubbleSource.source hδ ξ j x)) ∧
          (∀x∈frontier D.region,projected D (δ^2) ξ x+zeroField D (U σ) x=0) ∧
          (c σ=0 ↔ IsJacobiSolution D (potential D (δ,ξ))
            (DetunedData.source D hδ hρ hsep σ.val (U σ)) (U σ)) ∧
          (PDELibNextR24.GelfandWeakEquation.WeakOn D.region
            (fun x=>projected D (δ^2) ξ x+zeroField D (U σ) x)
            (DetunedData.load D δ ξ σ.val) (fun _=>0) ↔ c σ=0) ∧
          c σ=PDELibNextR29.SmoothAugmentedJacobi.multipliers D hδ ξ hball
            (potential D (δ,ξ)) (DetunedData.source D hδ hρ hsep σ.val (U σ)) (U σ)) ∧
        ∀ σ τ,‖w σ-w τ‖+‖c σ-c τ‖≤L*|σ.val-τ.val| := by
  obtain ⟨K,L,δN,hK,hL,hδN,H⟩ := DetunedCorrectionFamily.exists_uniform_family D hρ hM
  let δ₀ := min δN (ρ/(2*Real.exp 1*Real.exp 1))
  have hδ₀ : 0<δ₀ := lt_min hδN (by positivity)
  refine ⟨K,L,δ₀,hK,hL,hδ₀,?_⟩
  intro δ hδ ξ hsmall hinside
  have hsmallN : δ<δN := hsmall.trans_le (min_le_left _ _)
  have hsmallR : δ<ρ/(2*Real.exp 1*Real.exp 1) := hsmall.trans_le (min_le_right _ _)
  have hrad : (2*(δ*Real.exp 1))*Real.exp 1<ρ := by
    have H := (lt_div_iff₀ (by positivity : 0<2*Real.exp 1*Real.exp 1)).mp hsmallR
    nlinarith
  have hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp 1)⊆D.region :=
    (closedBall_subset_ball hrad).trans hinside
  obtain ⟨hsep,hball,w,a,ha,hlip⟩ := H δ hδ ξ hsmallN hinside
  let U := fun σ=>field D hδ ξ hball (w σ)
  have heq (σ : {σ : ℝ // |σ|≤M*δ}) :
      reduced D hδ hρ hsep 1 σ.val (U σ)=a σ :=
    reduced_eq_coefficients D hδ hρ hsep (by norm_num) σ.val (U σ) (a σ) (ha σ).2.1 hwide
  refine ⟨hsep,hball,w,hwide,?_,?_⟩
  · intro σ
    have hw := (ha σ).2.1
    dsimp only
    refine ⟨?_,?_,zeroField_continuous D hw,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [heq σ]
      exact hw
    · rw [heq σ]
      exact (ha σ).2.2.1
    · intro x hx
      exact zeroField_off D hw hx
    · exact zeroField_moments D hδ ξ hball (U σ) (w σ).property
    · exact total_weak_reduced D hδ hρ hsep (by norm_num) σ.val (U σ) (a σ) hw hwide
    · exact DetunedPDE.total_boundary D hδ hρ hsep σ.val (U σ) (a σ) hw
    · exact reduced_zero_iff_unaugmented D hδ hρ hsep (by norm_num) σ.val hball (U σ) (a σ) hw hwide
    · exact total_weak_zero_iff_reduced_zero D hδ hρ hsep (by norm_num) σ.val (U σ) (a σ) hw hwide
    · exact reduced_eq_residual_moments D hδ hρ hsep (by norm_num) σ.val hball (U σ) (a σ) hw hwide
  · intro σ τ
    dsimp only
    rw [heq σ,heq τ]
    exact hlip σ τ

end PDELibNextR39.NonlinearReducedFamily
