import PDELibNextR22.Bubble.SmoothWeakEquation
import PDELibNextR23.Bubble.ProjectedWeakData

/-!
# Genuine nonlinear weak equations for a locally continuous potential

Original private PDELib R24 proofs, 2026, by OpenAI Codex /weak_r24.
The equation is the actual Cartesian integral identity for Δu+V(exp(u)-1).
Its linearization is derived using locally continuous compact-test pairings,
not supplied as a fixed-point or inverse assumption. The smooth/C² equivalence
reuses the genuine R22 mollification theorem. The projected-potential alias
uses the original matchingLoad*exp(projected). Inherited Mathlib, PDELib and
DifferentialGeometry authors are acknowledged; personal research use only.
-/
noncomputable section
open Real Set Metric MeasureTheory Filter
open scoped ContDiff
namespace PDELibNextR24.ProjectedNonlinearWeakEquation
open PDELibNextR7.MovingProjection
open PDELibNextR7.Nonlinear.Exponential
open PDELibNextR14.PhysicalWeakGeometry
open PDELibNextR22.SmoothWeakEquation (pairing_integrable adjoint_pairing_eq)

/-- The original nonlinear PDE with ordinary compact smooth test functions. -/
def SmoothWeakOn (Ω : Set ℂ) (u V F : ℂ → ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆Ω →
    (∫x : ℂ,u x*Laplacian.laplacian φ x)+
      (∫x : ℂ,V x*(Real.exp (u x)-1)*φ x)=∫x : ℂ,F x*φ x

/-- The same nonlinear integral identity with compact C² tests. -/
def C2WeakOn (Ω : Set ℂ) (u V F : ℂ → ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ⊆Ω →
    (∫x : ℂ,u x*Laplacian.laplacian φ x)+
      (∫x : ℂ,V x*(Real.exp (u x)-1)*φ x)=∫x : ℂ,F x*φ x

/-- All pairings are actually integrable under local continuity only. -/
theorem test_integrable {Ω : Set ℂ} (ho : IsOpen Ω) {u V F φ : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω) (hF : ContinuousOn F Ω)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ⊆Ω) :
    Integrable (fun x : ℂ => u x*Laplacian.laplacian φ x) ∧
    Integrable (fun x : ℂ => V x*(Real.exp (u x)-1)*φ x) ∧
    Integrable (fun x : ℂ => F x*φ x) ∧
    Integrable (fun x : ℂ => V x*remainder (u x)*φ x) := by
  have hR : ContinuousOn (fun x => remainder (u x)) Ω := by
    unfold remainder
    exact ((Real.continuous_exp.comp_continuousOn hu).sub continuousOn_const).sub hu
  refine ⟨pairing_integrable ho hu (laplacian_continuous hφ)
    (hc.of_isClosed_subset (isClosed_tsupport _) laplacian_support)
    (laplacian_support.trans hs),?_,pairing_integrable ho hF hφ.continuous hc hs,?_⟩
  · exact pairing_integrable ho
      (hV.mul ((Real.continuous_exp.comp_continuousOn hu).sub continuousOn_const))
      hφ.continuous hc hs
  · exact pairing_integrable ho (hV.mul hR) hφ.continuous hc hs

/-- The true Taylor remainder converts the linear pairing to the original
nonlinear pairing; no PDE hypothesis appears in this identity. -/
theorem pairing_identity {Ω : Set ℂ} (ho : IsOpen Ω) {u V φ : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ⊆Ω) :
    (∫x : ℂ,u x*PDELibNextR15.WeakRemovableBasic.adjoint V φ x)+
      (∫x : ℂ,V x*remainder (u x)*φ x)=
    (∫x : ℂ,u x*Laplacian.laplacian φ x)+
      (∫x : ℂ,V x*(Real.exp (u x)-1)*φ x) := by
  rw [adjoint_pairing_eq ho hu hV hφ hc hs]
  have iUV : Integrable (fun x : ℂ => (u x*V x)*φ x) :=
    pairing_integrable ho (hu.mul hV) hφ.continuous hc hs
  have iN := (test_integrable ho hu hV hu hφ hc hs).2.2.2
  have hB : (∫x : ℂ,V x*(Real.exp (u x)-1)*φ x)=
      (∫x : ℂ,(u x*V x)*φ x)+(∫x : ℂ,V x*remainder (u x)*φ x) := by
    rw [←integral_add iUV iN]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by unfold remainder;ring
  rw [hB]
  ring

/-- Linearization under the original C² compact test class. -/
theorem c2_iff_linearized {Ω : Set ℂ} (ho : IsOpen Ω) {u V F : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω) (hF : ContinuousOn F Ω) :
    C2WeakOn Ω u V F ↔
    PDELibNextR22.SmoothWeakEquation.C2WeakOn Ω u V
      (fun x => F x-V x*remainder (u x)) := by
  constructor <;> intro h φ hφ hc hs
  all_goals
    have e := pairing_identity ho hu hV hφ hc hs
    obtain ⟨_,_,iF,iN⟩ := test_integrable ho hu hV hF hφ hc hs
    have iSub : (∫x : ℂ,(F x-V x*remainder (u x))*φ x)=
        (∫x : ℂ,F x*φ x)-(∫x : ℂ,V x*remainder (u x)*φ x) := by
      simp only [sub_mul]
      exact integral_sub iF iN
    have h' := h φ hφ hc hs
    linarith

/-- Linearization directly under the conventional C∞ compact test class. -/
theorem smooth_iff_linearized {Ω : Set ℂ} (ho : IsOpen Ω) {u V F : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω) (hF : ContinuousOn F Ω) :
    SmoothWeakOn Ω u V F ↔
    PDELibNextR22.SmoothWeakEquation.SmoothWeakOn Ω u V
      (fun x => F x-V x*remainder (u x)) := by
  constructor <;> intro h φ hφ hc hs
  all_goals
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    have e := pairing_identity ho hu hV hφ2 hc hs
    obtain ⟨_,_,iF,iN⟩ := test_integrable ho hu hV hF hφ2 hc hs
    have iSub : (∫x : ℂ,(F x-V x*remainder (u x))*φ x)=
        (∫x : ℂ,F x*φ x)-(∫x : ℂ,V x*remainder (u x)*φ x) := by
      simp only [sub_mul]
      exact integral_sub iF iN
    have h' := h φ hφ hc hs
    linarith

/-- Actual mollification makes both nonlinear test formulations equivalent. -/
theorem smooth_iff_c2 {Ω : Set ℂ} (ho : IsOpen Ω) {u V F : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω) (hF : ContinuousOn F Ω) :
    SmoothWeakOn Ω u V F ↔ C2WeakOn Ω u V F := by
  have hR : ContinuousOn (fun x => remainder (u x)) Ω := by
    unfold remainder
    exact ((Real.continuous_exp.comp_continuousOn hu).sub continuousOn_const).sub hu
  have hload : ContinuousOn (fun x => F x-V x*remainder (u x)) Ω := hF.sub (hV.mul hR)
  exact (smooth_iff_linearized ho hu hV hF).trans
    ((PDELibNextR22.SmoothWeakEquation.smooth_iff_c2 ho hu hV hload).trans
      (c2_iff_linearized ho hu hV hF).symm)

/-- Changing a load only outside the test domain does not change the actual
linear weak equation. No extension regularity is needed. -/
theorem linear_load_congr {Ω : Set ℂ} {u V F G : ℂ → ℝ}
    (hFG : ∀x∈Ω,F x=G x)
    (h : PDELibNextR22.SmoothWeakEquation.SmoothWeakOn Ω u V F) :
    PDELibNextR22.SmoothWeakEquation.SmoothWeakOn Ω u V G := by
  intro φ hφ hc hs
  apply (h φ hφ hc hs).trans
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    by_cases hx : φ x=0
    · simp [hx]
    · rw [hFG x (hs (subset_tsupport _ hx))]

/-- The nonlinear equation depends only on the physical field and load in
the test domain, not on their arbitrary values outside it. -/
theorem smooth_congr {Ω : Set ℂ} {u v V F G : ℂ → ℝ}
    (huv : ∀x∈Ω,u x=v x) (hFG : ∀x∈Ω,F x=G x)
    (h : SmoothWeakOn Ω u V F) : SmoothWeakOn Ω v V G := by
  intro φ hφ hc hs
  have hA : (∫x : ℂ,u x*Laplacian.laplacian φ x)=
      ∫x : ℂ,v x*Laplacian.laplacian φ x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      by_cases hx : Laplacian.laplacian φ x=0
      · simp [hx]
      · rw [huv x (hs (laplacian_support (subset_tsupport _ hx)))]
  have hB : (∫x : ℂ,V x*(Real.exp (u x)-1)*φ x)=
      ∫x : ℂ,V x*(Real.exp (v x)-1)*φ x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      by_cases hx : φ x=0
      · simp [hx]
      · rw [huv x (hs (subset_tsupport _ hx))]
  have hC : (∫x : ℂ,F x*φ x)=∫x : ℂ,G x*φ x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      by_cases hx : φ x=0
      · simp [hx]
      · rw [hFG x (hs (subset_tsupport _ hx))]
  rw [←hA,←hB,←hC]
  exact h φ hφ hc hs

/-- The actual matching projected-potential nonlinear correction PDE. -/
def WeakEquation (D : Domain) (δ : ℝ) (ξ : ℂ) (T : ℝ) (u F : ℂ → ℝ) : Prop :=
  SmoothWeakOn (ball ξ (δ*Real.exp T)) u (PDELibNextR23.ProjectedCoefficient.potential D δ ξ) F

/-- Specialization to the original geometric projected potential; only the
physical candidate and source continuity are required. -/
theorem linearize {D : Domain} {δ d r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) {u F : ℂ → ℝ}
    (hu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (hF : ContinuousOn F (closedBall ξ (δ*Real.exp T)))
    (h : WeakEquation D δ ξ T u F) :
    PDELibNextR22.SmoothWeakEquation.SmoothWeakOn (ball ξ (δ*Real.exp T)) u
      (PDELibNextR23.ProjectedCoefficient.potential D δ ξ)
      (fun x => F x-PDELibNextR23.ProjectedCoefficient.potential D δ ξ x*remainder (u x)) :=
  (smooth_iff_linearized isOpen_ball (hu.mono ball_subset_closedBall)
    ((PDELibNextR23.ProjectedWeakData.potential_continuousOn hδ hd hsep hball hrT).mono
      ball_subset_closedBall) (hF.mono ball_subset_closedBall)).mp h

end PDELibNextR24.ProjectedNonlinearWeakEquation
