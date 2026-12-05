import PDELibNextR21.Bubble.WeakEquationAlgebra
import PDELibNextR18.Bubble.NonlinearWeakBase

/-!
# Actual nonlinear weak equations and their proved linearization

Original private PDELib R22 proofs, 2026, by OpenAI Codex (contributor nonlinear_weak_r22). The candidate is only continuous on the actual
closed disk. Every compact-test integral is justified from that local
continuity. Algebra derives the linearized load; no inverse, fixed-point,
representation, or differentiated-candidate premise is supplied.
Inherited Mathlib and PDELib authorship and personal research use are retained.
-/
noncomputable section
open Real Set Metric MeasureTheory Filter
namespace PDELibNextR22.NonlinearWeakEquation
open PDELibNextR7.MovingProjection
open PDELibNextR7.Nonlinear.Exponential
open PDELibNextR14.PhysicalWeakGeometry
open PDELibNextR21.WeakEquationAlgebra

/-- The physical nonlinear correction equation on the actual open disk.
The test class is global C² compactly supported inside that disk. -/
def WeakEquation (δ : ℝ) (ξ : ℂ) (T : ℝ) (u F : ℂ → ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    tsupport φ ⊆ ball ξ (δ*Real.exp T) →
    (∫ x : ℂ, u x*Laplacian.laplacian φ x)+
      (∫ x : ℂ, Real.exp (wholeBubble (δ^2) ξ x)*(Real.exp (u x)-1)*φ x)=
      ∫ x : ℂ, F x*φ x

/-- Actual integrability of the three nonlinear weak pairings and the
Taylor-remainder pairing follows from closed-disk continuity alone. -/
theorem test_integrable {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u F φ : ℂ → ℝ}
    (cu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (cF : ContinuousOn F (closedBall ξ (δ*Real.exp T)))
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball ξ (δ*Real.exp T)) :
    Integrable (fun x : ℂ => u x*Laplacian.laplacian φ x) ∧
    Integrable (fun x : ℂ => Real.exp (wholeBubble (δ^2) ξ x)*(Real.exp (u x)-1)*φ x) ∧
    Integrable (fun x : ℂ => F x*φ x) ∧
    Integrable (fun x : ℂ => Real.exp (wholeBubble (δ^2) ξ x)*remainder (u x)*φ x) := by
  have hV : Continuous (fun x => Real.exp (wholeBubble (δ^2) ξ x)) :=
    Real.continuous_exp.comp (wholeBubble_continuous (sq_pos_of_pos hδ) ξ)
  have hR : ContinuousOn (fun x => remainder (u x)) (closedBall ξ (δ*Real.exp T)) := by
    unfold remainder
    exact ((Real.continuous_exp.comp_continuousOn cu).sub continuousOn_const).sub cu
  have hs' : tsupport φ ⊆ closedBall ξ (δ*Real.exp T) :=
    fun _ hx => ball_subset_closedBall (hs hx)
  refine ⟨test_product_integrable ξ cu (laplacian_continuous hφ)
    (hc.of_isClosed_subset (isClosed_tsupport _) laplacian_support)
    (fun _ hx => hs' (laplacian_support hx)), ?_,
    test_product_integrable ξ cF hφ.continuous hc hs', ?_⟩
  · exact test_product_integrable ξ
      (hV.continuousOn.mul ((Real.continuous_exp.comp_continuousOn cu).sub continuousOn_const))
      hφ.continuous hc hs'
  · exact test_product_integrable ξ (hV.continuousOn.mul hR) hφ.continuous hc hs'

/-- The weak adjoint pairing plus the actual Taylor remainder equals the
original nonlinear left side. This identity does not use the PDE. -/
theorem pairing_identity {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u φ : ℂ → ℝ}
    (cu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball ξ (δ*Real.exp T)) :
    (∫ x : ℂ, u x*PDELibNextR15.WeakRemovableBasic.adjoint
      (fun y => Real.exp (wholeBubble (δ^2) ξ y)) φ x)+
    (∫ x : ℂ, Real.exp (wholeBubble (δ^2) ξ x)*remainder (u x)*φ x)=
    (∫ x : ℂ, u x*Laplacian.laplacian φ x)+
    (∫ x : ℂ, Real.exp (wholeBubble (δ^2) ξ x)*(Real.exp (u x)-1)*φ x) := by
  obtain ⟨iA,iB,_,iN⟩ := test_integrable hδ ξ cu cu hφ hc hs
  have iL := adjoint_product_integrable hδ ξ cu hφ hc hs
  rw [←integral_add iL iN,←integral_add iA iB]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    unfold PDELibNextR15.WeakRemovableBasic.adjoint remainder
    ring

/-- The original nonlinear PDE is equivalent to the actual linear weak
equation with the proved exponential-remainder load. -/
theorem iff_linearized {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u F : ℂ → ℝ}
    (cu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (cF : ContinuousOn F (closedBall ξ (δ*Real.exp T))) :
    WeakEquation δ ξ T u F ↔
    PDELibNextR21.WeakFourierEquation.WeakEquation δ ξ T u
      (fun x => F x-Real.exp (wholeBubble (δ^2) ξ x)*remainder (u x)) := by
  constructor <;> intro h φ hφ hc hs
  all_goals
    have e := pairing_identity hδ ξ cu hφ hc hs
    obtain ⟨_,_,iF,iN⟩ := test_integrable hδ ξ cu cF hφ hc hs
    have iSub : (∫ x : ℂ,
        (F x-Real.exp (wholeBubble (δ^2) ξ x)*remainder (u x))*φ x)=
        (∫ x : ℂ, F x*φ x)-
        (∫ x : ℂ, Real.exp (wholeBubble (δ^2) ξ x)*remainder (u x)*φ x) := by
      simp only [sub_mul]
      exact integral_sub iF iN
    have h' := h φ hφ hc hs
    linarith

/-- Forward conversion used for physical weak-candidate identification. -/
theorem linearize {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u F : ℂ → ℝ}
    (cu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (cF : ContinuousOn F (closedBall ξ (δ*Real.exp T)))
    (h : WeakEquation δ ξ T u F) :
    PDELibNextR21.WeakFourierEquation.WeakEquation δ ξ T u
      (fun x => F x-Real.exp (wholeBubble (δ^2) ξ x)*remainder (u x)) :=
  (iff_linearized hδ ξ cu cF).mp h

end PDELibNextR22.NonlinearWeakEquation
