import PDELibNextR21.Bubble.WeakFourierTransport
import PDELibNextR21.Bubble.WeakFourierTest
import PDELibNextR21.Bubble.AnnularRegularity

/-!
# Actual physical weak disk equation implies every weak Fourier ODE

Original private PDELib R21 proofs by OpenAI Codex, 2026. The input is the
Cartesian volume-integral identity for every actual compact C² test in the
physical disk. Explicit annular tests, the proved Laplacian pullback and actual
polar/Fubini transport yield the one-dimensional weak equation. No physical
C² regularity or modal equation is assumed. Reuses inherited PDELib/Mathlib
proofs with original authorship retained. Personal research use only.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace PDELibNextR21.WeakFourierEquation
open PDELibNextR13.PolarDifferential
open PDELibNextR19.ClassicalFourierCalculus
open PDELibNextR19.ClassicalFourier
open PDELibNextR15.WeakRemovableBasic
open PDELibNextR21.WeakFourierTest
open PDELibNextR20.ContinuousDiskExtension

/-- The original Cartesian weak equation on the physical open disk. -/
def WeakEquation (δ : ℝ) (ξ : ℂ) (T : ℝ) (u F : ℂ → ℝ) : Prop :=
  ∀φ : ℂ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    tsupport φ ⊆ Metric.ball ξ (δ*Real.exp T) →
    (∫x : ℂ, u x*adjoint
      (fun y => Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ y)) φ x)=
      ∫x : ℂ, F x*φ x

set_option maxHeartbeats 300000 in
/-- Every compact radial test gives the actual Fourier weak operator identity. -/
theorem modal {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u F : ℂ → ℝ}
    (hu : Continuous u) (hF : Continuous F) (hw : WeakEquation δ ξ T u F)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ Iio T) (b : Bool) (n : ℕ) :
    (∫t : ℝ, radialAdjoint n η t*coefficient δ ξ u b n t)=
      ∫t : ℝ, η t*PDELibNextR8.FourierSource.angularSource δ ξ F (trig b n) t := by
  let φ := AnnularTest.test δ ξ η b n
  let V := fun x => Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)
  have hφ : ContDiff ℝ 2 φ := AnnularTest.test_contDiff hδ ξ hη hc b n
  have hcφ : HasCompactSupport φ := AnnularTest.test_compact hδ ξ hc b n
  have hsφ : tsupport φ ⊆ Metric.ball ξ (δ*Real.exp T) :=
    AnnularTest.test_support_ball hδ ξ hc hs b n
  have hV : Continuous V := Real.continuous_exp.comp
    (PDELibNextR7.MovingProjection.wholeBubble_continuous (sq_pos_of_pos hδ) ξ)
  have hψ : Continuous (adjoint V φ) :=
    adjoint_continuous isOpen_univ hV.continuousOn hφ (by intro x _; trivial)
  have hcψ : HasCompactSupport (adjoint V φ) :=
    hcφ.of_isClosed_subset (isClosed_tsupport _) (adjoint_support V φ)
  have HL := WeakFourierTransport.transport (ψ := adjoint V φ) (u := u)
    (q := radialAdjoint n η) (k := trig b n) hδ ξ hψ hcψ hu
    (radialAdjoint_continuous n hη) (radialAdjoint_compact n hc)
    (trig_contDiff b n (m:=0)).continuous (trig_periodic b n)
    (physical_adjoint hδ ξ hφ hη b n (AnnularTest.test_pullback hδ ξ η b n))
  have HR := WeakFourierTransport.transport (ψ := φ) (u := F)
    (q := fun t => (δ*Real.exp t)^2*η t) (k := trig b n) hδ ξ hφ.continuous hcφ hF
    (((continuous_const.mul Real.continuous_exp).pow 2).mul hη.continuous)
    (hc.mul_left : HasCompactSupport (fun t => (δ*Real.exp t)^2*η t))
    (trig_contDiff b n (m:=0)).continuous (trig_periodic b n)
    (fun t θ => by dsimp [φ];rw [AnnularTest.test_pullback hδ ξ η b n];ring)
  have H := hw φ hφ hcφ hsφ
  have E : (∫x : ℂ, adjoint V φ x*u x)=(∫x : ℂ, φ x*F x) := by
    simpa only [mul_comm] using H
  rw [HL,HR] at E
  have E' := mul_left_cancel₀ Real.pi_ne_zero E
  calc
    _ = ∫t : ℝ, ((δ*Real.exp t)^2*η t)*coefficient δ ξ F b n t := E'
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by dsimp only;rw [angularSource_eq];ring

/-- Rearranged as the distributional second derivative, with actual compact
integrability justifying the separation of the lower-order term. -/
theorem second {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u F : ℂ → ℝ}
    (hu : Continuous u) (hF : Continuous F) (hw : WeakEquation δ ξ T u F)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ Iio T) (b : Bool) (n : ℕ) :
    (∫t : ℝ, deriv (deriv η) t*coefficient δ ξ u b n t)=
      ∫t : ℝ, η t*(((n:ℝ)^2-2*PDELibBubble.Jacobi.p t)*coefficient δ ξ u b n t+
        PDELibNextR8.FourierSource.angularSource δ ξ F (trig b n) t) := by
  let a := coefficient δ ξ u b n
  let g := PDELibNextR8.FourierSource.angularSource δ ξ F (trig b n)
  have ca : Continuous a := coefficient_continuous hδ ξ hu b n
  have cg : Continuous g := PDELibNextR8.FourierSource.angularSource_continuous δ ξ hF
    (trig_contDiff b n (m:=0)).continuous
  have cp : Continuous PDELibBubble.Jacobi.p := by
    unfold PDELibBubble.Jacobi.p
    exact continuous_const.sub (PDELibBubble.Jacobi.cz.pow 2)
  have C : ContDiff ℝ 1 (deriv η) := hη.deriv'
  have I : Integrable (fun t => deriv (deriv η) t*a t) :=
    ((C.continuous_deriv (by norm_num)).mul ca).integrable_of_hasCompactSupport
      hc.deriv.deriv.mul_right
  have J : Integrable (fun t => (2*PDELibBubble.Jacobi.p t-(n:ℝ)^2)*η t*a t) :=
    ((((continuous_const.mul cp).sub continuous_const).mul hη.continuous).mul ca).integrable_of_hasCompactSupport hc.mul_left.mul_right
  have K : Integrable (fun t => η t*g t) :=
    (hη.continuous.mul cg).integrable_of_hasCompactSupport hc.mul_right
  have H := modal hδ ξ hu hF hw hη hc hs b n
  have L : (∫t, deriv (deriv η) t*a t)+
      (∫t, (2*PDELibBubble.Jacobi.p t-(n:ℝ)^2)*η t*a t)=∫t, η t*g t := by
    rw [←integral_add I J]
    convert H using 1
    congr 1;funext t;dsimp [radialAdjoint,a];ring
  calc
    _ = (∫t, η t*g t)-(∫t, (2*PDELibBubble.Jacobi.p t-(n:ℝ)^2)*η t*a t) := by linarith
    _ = ∫t, η t*g t-(2*PDELibBubble.Jacobi.p t-(n:ℝ)^2)*η t*a t :=
      (integral_sub K J).symm
    _ = _ := by congr 1;funext t;dsimp [a,g];ring

end PDELibNextR21.WeakFourierEquation
