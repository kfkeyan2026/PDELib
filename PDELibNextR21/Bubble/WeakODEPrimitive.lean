import PDELibNextR11.Bubble.HighWeakRadial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Actual twice-integrated primitive for continuous one-dimensional loads

Original private PDELib R21 proofs, 2026. Author: PDELib implementation agent
(/root), for the commissioning researcher's personal use. Reuses Mathlib FTC
and R11's proved compact-test integration by parts; their authors and source
notices are retained. No weak-to-classical implication is assumed here.
-/
noncomputable section
open Real Set MeasureTheory
open scoped ContDiff
namespace PDELibNextR21.WeakODEPrimitive

def first (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in a..t, f s

def second (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in a..t, first a f s

theorem first_hasDerivAt (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (first a f) (f t) t :=
  (hf.integral_hasStrictDerivAt a t).hasDerivAt

theorem first_continuous (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (first a f) :=
  (show Differentiable ℝ (first a f) from
    fun t => (first_hasDerivAt a hf t).differentiableAt).continuous

theorem second_hasDerivAt (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (second a f) (first a f t) t :=
  ((first_continuous a hf).integral_hasStrictDerivAt a t).hasDerivAt

theorem second_deriv (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    deriv (second a f) = first a f :=
  funext fun t => (second_hasDerivAt a hf t).deriv

theorem second_hasSecondDerivAt (a : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (t : ℝ) :
    HasDerivAt (deriv (second a f)) (f t) t := by
  rw [second_deriv a hf]
  exact first_hasDerivAt a hf t

theorem second_contDiff (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    ContDiff ℝ 2 (second a f) := by
  have hfirst : ContDiff ℝ 1 (first a f) := contDiff_one_iff_deriv.mpr
    ⟨fun t => (first_hasDerivAt a hf t).differentiableAt, by
      convert hf using 1
      exact funext fun t => (first_hasDerivAt a hf t).deriv⟩
  change ContDiff ℝ ((1 : ℕ∞ω)+1) (second a f)
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun t => (second_hasDerivAt a hf t).differentiableAt, by simp, ?_⟩
  rw [second_deriv a hf]
  exact hfirst

theorem second_weak (a : ℝ) {f η : ℝ → ℝ} (hf : Continuous f)
    (hη : ContDiff ℝ 2 η) (hs : HasCompactSupport η) :
    (∫ t : ℝ, second a f t * deriv (deriv η) t) = ∫ t : ℝ, f t * η t := by
  rw [PDELibNextR11.HighWeakRadial.integral_second_transfer (second_contDiff a hf) hη hs]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [(second_hasSecondDerivAt a hf t).deriv]

theorem second_base (a : ℝ) (f : ℝ → ℝ) : second a f a = 0 := by
  simp [second]

theorem second_deriv_base (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    deriv (second a f) a = 0 := by
  rw [second_deriv a hf]
  simp [first]

end PDELibNextR21.WeakODEPrimitive
