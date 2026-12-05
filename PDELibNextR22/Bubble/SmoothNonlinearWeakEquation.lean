import PDELibNextR22.Bubble.SmoothWeakEquation
import PDELibNextR22.Bubble.NonlinearWeakEquation

/-!
# The actual exponential correction PDE with compact smooth tests

Original private PDELib R22 proofs, 2026; implementation: smooth_tests_r22.
Actual integral algebra from nonlinear_weak_r22 is combined with the proved
compact mollification bridge. Thus conventional C∞ test functions suffice for
the physical nonlinear weak-candidate interfaces, with no fixed-point premise
or classical regularity of the candidate. Inherited PDELib, Mathlib and
DifferentialGeometry authors are acknowledged. Personal research use only;
no publication or external transmission.
-/
noncomputable section
open Set Metric MeasureTheory Filter
open PDELibNextR7.MovingProjection
open PDELibNextR7.Nonlinear.Exponential
open scoped ContDiff
namespace PDELibNextR22.SmoothNonlinearWeakEquation

/-- The actual exponential correction PDE, tested only against compact C∞
functions strictly supported inside the physical open disk. -/
def WeakEquation (δ : ℝ) (ξ : ℂ) (T : ℝ) (u F : ℂ → ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ ball ξ (δ*Real.exp T) →
    (∫ x : ℂ, u x*Laplacian.laplacian φ x)+
      (∫ x : ℂ, Real.exp (wholeBubble (δ^2) ξ x)*(Real.exp (u x)-1)*φ x)=
      ∫ x : ℂ, F x*φ x

/-- Actual linearization with the same C∞ test class. All integral algebra
is justified by the previously proved local pairing integrability. -/
theorem iff_linearized {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u F : ℂ → ℝ}
    (cu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (cF : ContinuousOn F (closedBall ξ (δ*Real.exp T))) :
    WeakEquation δ ξ T u F ↔
    SmoothWeakEquation.SmoothDiskEquation δ ξ T u
      (fun x => F x-Real.exp (wholeBubble (δ^2) ξ x)*remainder (u x)) := by
  constructor <;> intro h φ hφ hc hs
  all_goals
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    have e := NonlinearWeakEquation.pairing_identity hδ ξ cu hφ2 hc hs
    obtain ⟨_,_,iF,iN⟩ := NonlinearWeakEquation.test_integrable hδ ξ cu cF hφ2 hc hs
    have iSub : (∫ x : ℂ,
        (F x-Real.exp (wholeBubble (δ^2) ξ x)*remainder (u x))*φ x)=
        (∫ x : ℂ, F x*φ x)-
        (∫ x : ℂ, Real.exp (wholeBubble (δ^2) ξ x)*remainder (u x)*φ x) := by
      simp only [sub_mul]
      exact integral_sub iF iN
    have h' := h φ hφ hc hs
    linarith

/-- The conventional smooth-test nonlinear PDE is equivalent to the R22
C²-test PDE. Closed-disk continuity is the only candidate regularity assumed. -/
theorem iff_c2 {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u F : ℂ → ℝ}
    (cu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (cF : ContinuousOn F (closedBall ξ (δ*Real.exp T))) :
    WeakEquation δ ξ T u F ↔ NonlinearWeakEquation.WeakEquation δ ξ T u F := by
  have hV : Continuous (fun x => Real.exp (wholeBubble (δ^2) ξ x)) :=
    Real.continuous_exp.comp (wholeBubble_continuous (sq_pos_of_pos hδ) ξ)
  have hR : ContinuousOn (fun x => remainder (u x)) (closedBall ξ (δ*Real.exp T)) := by
    unfold remainder
    exact ((Real.continuous_exp.comp_continuousOn cu).sub continuousOn_const).sub cu
  have hload : ContinuousOn
      (fun x => F x-Real.exp (wholeBubble (δ^2) ξ x)*remainder (u x))
      (closedBall ξ (δ*Real.exp T)) := cF.sub (hV.continuousOn.mul hR)
  exact (iff_linearized hδ ξ cu cF).trans
    ((SmoothWeakEquation.smoothWeakEquation_iff hδ ξ
      (cu.mono ball_subset_closedBall) (hload.mono ball_subset_closedBall)).trans
      (NonlinearWeakEquation.iff_linearized hδ ξ cu cF).symm)

/-- Direct entry from conventional smooth nonlinear tests into the actual
R21 linear weak inverse interface, with the derived nonlinear remainder load. -/
theorem linearize {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u F : ℂ → ℝ}
    (cu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (cF : ContinuousOn F (closedBall ξ (δ*Real.exp T)))
    (h : WeakEquation δ ξ T u F) :
    PDELibNextR21.WeakFourierEquation.WeakEquation δ ξ T u
      (fun x => F x-Real.exp (wholeBubble (δ^2) ξ x)*remainder (u x)) :=
  NonlinearWeakEquation.linearize hδ ξ cu cF ((iff_c2 hδ ξ cu cF).mp h)

end PDELibNextR22.SmoothNonlinearWeakEquation
