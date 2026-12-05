import PDELibNextR10.Bubble.HighHalfSeries
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Actual high Green channels against compactly supported radial tests

Original private PDELib R11 proofs (2026). The actual R10 improper Green
formula, not a hypothesized inverse, is integrated twice by parts. All products
are genuinely integrable because the C² test is compactly supported. The domain
version identifies the right-hand side with the original physical angular
source on the support of the test. These are logarithmic-channel weak identities;
no unrestricted multidimensional PDE synthesis or center removability is claimed.
Mathlib calculus and integration-by-parts are reused with their original authors.
-/
noncomputable section
open Real Set MeasureTheory
open scoped ContDiff
namespace PDELibNextR11.HighWeakRadial
open PDELibBubble.Jacobi (p cz)
open PDELibNextR10.HighHalfLine

/-- The genuine high-channel inverse is C² for a continuous load. -/
theorem inverse_contDiff {n : ℝ} (hn : 1<n) (T : ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) : ContDiff ℝ 2 (inverse T n g) := by
  let v' := fun s => slope T n g s-(source T n g T/PDELibNextR6.AngularGreen.q n T)*
    PDELibNextR6.AngularGreen.dq n s
  have E : deriv (inverse T n g)=v' := funext fun t => (inverse_deriv T n t hg).deriv
  have DD : Differentiable ℝ v' := fun t => (inverse_second_deriv hn T t hg).differentiableAt
  have EE : deriv v'=fun t => (n^2-2*p t)*inverse T n g t+g t :=
    funext fun t => (inverse_second_deriv hn T t hg).deriv
  have cp : Continuous p := by unfold p;exact continuous_const.sub (cz.pow 2)
  have C : ContDiff ℝ 1 v' := contDiff_one_iff_deriv.mpr ⟨DD,by
    rw [EE];exact ((continuous_const.sub (continuous_const.mul cp)).mul
      (inverse_continuous T n hg)).add hg⟩
  change ContDiff ℝ ((1:ℕ∞ω)+1) (inverse T n g)
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun t => (inverse_deriv T n t hg).differentiableAt,by simp,?_⟩
  rw [E]
  exact C

/-- Two actual integrations by parts, with integrability proved from compact
support rather than supplied as an opaque hypothesis. -/
theorem integral_second_transfer {v η : ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (hη : ContDiff ℝ 2 η) (hs : HasCompactSupport η) :
    (∫ t : ℝ, v t*deriv (deriv η) t)=(∫ t : ℝ, deriv (deriv v) t*η t) := by
  have hv' : ContDiff ℝ 1 (deriv v) := hv.deriv'
  have hη' : ContDiff ℝ 1 (deriv η) := hη.deriv'
  have I₁ : Integrable (v*deriv (deriv η)) :=
    (hv.continuous.mul (hη'.continuous_deriv (by norm_num))).integrable_of_hasCompactSupport hs.deriv.deriv.mul_left
  have I₂ : Integrable (deriv v*deriv η) :=
    (hv'.continuous.mul hη'.continuous).integrable_of_hasCompactSupport hs.deriv.mul_left
  have I₃ : Integrable (v*deriv η) :=
    (hv.continuous.mul hη'.continuous).integrable_of_hasCompactSupport hs.deriv.mul_left
  have I₄ : Integrable (deriv (deriv v)*η) :=
    ((hv'.continuous_deriv (by norm_num)).mul hη.continuous).integrable_of_hasCompactSupport hs.mul_left
  have I₅ : Integrable (deriv v*η) :=
    (hv'.continuous.mul hη.continuous).integrable_of_hasCompactSupport hs.mul_left
  have A := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u:=v) (v:=deriv η) (u':=deriv v) (v':=deriv (deriv η))
    (fun t _ => (hv.differentiable (by norm_num) t).hasDerivAt)
    (fun t _ => (hη'.differentiable (by norm_num) t).hasDerivAt) I₁ I₂ I₃
  have B := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u:=deriv v) (v:=η) (u':=deriv (deriv v)) (v':=deriv η)
    (fun t _ => (hv'.differentiable (by norm_num) t).hasDerivAt)
    (fun t _ => (hη.differentiable (by norm_num) t).hasDerivAt) I₂ I₄ I₅
  rw [A,B,neg_neg]

/-- Radial adjoint test for the actual n-th channel. -/
def radialTest (n : ℝ) (η : ℝ → ℝ) (t : ℝ) :=
  deriv (deriv η) t+(2*p t-n^2)*η t

theorem radialTest_continuous (n : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) :
    Continuous (radialTest n η) := by
  have C : ContDiff ℝ 1 (deriv η) := hη.deriv'
  have cp : Continuous p := by unfold p;exact continuous_const.sub (cz.pow 2)
  exact (C.continuous_deriv (by norm_num)).add
    (((continuous_const.mul cp).sub continuous_const).mul hη.continuous)

theorem radialTest_compact (n : ℝ) {η : ℝ → ℝ} (hs : HasCompactSupport η) :
    HasCompactSupport (radialTest n η) := hs.deriv.deriv.add hs.mul_left

/-- A weak identity for the constructed Green formula, with no derivative of
an infinite series and no assumed inverse identity. -/
theorem inverse_weak {n : ℝ} (hn : 1<n) (T : ℝ) {g η : ℝ → ℝ}
    (hg : Continuous g) (hη : ContDiff ℝ 2 η) (hs : HasCompactSupport η) :
    (∫ t : ℝ, inverse T n g t*radialTest n η t)=(∫ t : ℝ, g t*η t) := by
  have hv := inverse_contDiff hn T hg
  have C : ContDiff ℝ 1 (deriv η) := hη.deriv'
  have cp : Continuous p := by unfold p;exact continuous_const.sub (cz.pow 2)
  have I₁ : Integrable (fun t => inverse T n g t*deriv (deriv η) t) :=
    (hv.continuous.mul (C.continuous_deriv (by norm_num))).integrable_of_hasCompactSupport hs.deriv.deriv.mul_left
  have I₂ : Integrable (fun t => inverse T n g t*((2*p t-n^2)*η t)) :=
    (hv.continuous.mul (((continuous_const.mul cp).sub continuous_const).mul hη.continuous)).integrable_of_hasCompactSupport hs.mul_left.mul_left
  have hv' : ContDiff ℝ 1 (deriv (inverse T n g)) := hv.deriv'
  have I₃ : Integrable (fun t => deriv (deriv (inverse T n g)) t*η t) :=
    ((hv'.continuous_deriv (by norm_num)).mul hη.continuous).integrable_of_hasCompactSupport hs.mul_left
  calc
    _ = (∫ t : ℝ, inverse T n g t*deriv (deriv η) t)+
        (∫ t : ℝ, inverse T n g t*((2*p t-n^2)*η t)) := by
      simp only [radialTest,mul_add]
      exact integral_add I₁ I₂
    _ = (∫ t : ℝ, deriv (deriv (inverse T n g)) t*η t)+
        (∫ t : ℝ, inverse T n g t*((2*p t-n^2)*η t)) := by
      rw [integral_second_transfer hv hη hs]
    _ = (∫ t : ℝ, deriv (deriv (inverse T n g)) t*η t+
        inverse T n g t*((2*p t-n^2)*η t)) := (integral_add I₃ I₂).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with t
      have H := right_inverse hn T t hg
      linear_combination η t*H

open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR9.LocalHighMode (coefficients coefficients_continuous)

/-- The radial weak equation contains the original domain source on all test
points, not the arbitrary extension used to define its global coefficients. -/
theorem physical_weak (D : Domain) {δ r n T : ℝ} (hδ : 0<δ) (hn : 1<n) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {angular : ℕ → ℝ → ℝ}
    (hac : ∀ k, Continuous (angular k)) (k : ℕ) {η : ℝ → ℝ}
    (hη : ContDiff ℝ 2 η) (hs : HasCompactSupport η) (hsub : Function.support η ⊆ Iic T) :
    (∫ t : ℝ, inverse T n (coefficients D hδ ξ S hball angular k) t*radialTest n η t)=
      (∫ t : ℝ, angularSource δ ξ (physicalData D (δ^2) ξ S) (angular k) t*η t) := by
  rw [inverse_weak hn T (coefficients_continuous D hδ ξ S hball hac k) hη hs]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : η t=0
  · simp [ht]
  · unfold coefficients
    rw [angular_agrees D hδ ξ S hball hr (hsub ht) (angular k)]

end PDELibNextR11.HighWeakRadial
