import PDELibNextR16.Bubble.LowWeakMode
import PDELibNextR14.Bubble.PeriodicWeak

/-!
# The true low-mode ODE tested over a complete angular period

Original private PDELib R16 proof, OpenAI Codex. The inherited actual smooth
angular partition eliminates both derivative-error integrals. No angular seam
restriction and no presumed periodic weak identity are used. Preserve all
inherited author/source notices; personal research use only.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR16.LowWeakPeriod
open PDELibNextR11 HighWeakSeries HighWeakTensor
open PDELibNextR12 GeneralWeakTest
open PDELibNextR13 PolarDifferential PolarSupport AngularPhysical
open PDELibNextR14 PeriodicCutoff PeriodicWeak
open PDELibBubble.Jacobi (p)

/-- The actual separated ODE yields one complete period of the physical test
pullback, with both compact angular-cutoff errors proved to cancel. -/
theorem physical_period {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (b : Bool) (n : ℝ)
    {v g : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (hg : Continuous g)
    (he : ∀t, deriv (deriv v) t+(2*p t-n^2)*v t=g t)
    (pa : Function.Periodic (angular b n) (2*Real.pi))
    {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hsf : HasCompactSupport f) (hξ : ξ∉tsupport f) :
    (∫t : ℝ, ∫θ in Ioo (-Real.pi) Real.pi,
      v t*angular b n θ*test (pullback δ ξ f) (t,θ))=
    (∫t : ℝ, ∫θ in Ioo (-Real.pi) Real.pi,
      g t*angular b n θ*pullback δ ξ f (t,θ)) := by
  let Φ := pullback δ ξ f
  let Ψ := chartTest δ ξ f cutoff
  have hΦ : ContDiff ℝ 2 Φ := pullback_contDiff δ ξ hf
  have hΨ : ContDiff ℝ 2 Ψ := chartTest_contDiff δ ξ hf cutoff_contDiff
  have sΨ : HasCompactSupport Ψ := chartTest_compact_of_physical hδ ξ hsf hξ cutoff_compact
  have ca := (HighWeakTensor.angular_contDiff b n).continuous
  have LI : Integrable (fun z : ℝ × ℝ => v z.1*angular b n z.2*test Ψ z) cylinderMeasure :=
    (((hv.continuous.comp continuous_fst).mul (ca.comp continuous_snd)).mul
      (test_continuous hΨ)).integrable_of_hasCompactSupport (test_compact sΨ).mul_left
  have RI : Integrable (fun z : ℝ × ℝ => g z.1*angular b n z.2*Ψ z) cylinderMeasure :=
    (((hg.comp continuous_fst).mul (ca.comp continuous_snd)).mul hΨ.continuous).integrable_of_hasCompactSupport sΨ.mul_left
  have W := LowWeakMode.mode_weak b n hv he hΨ sΨ
  rw [integral_prod _ LI,integral_prod _ RI] at W
  have L (t : ℝ) : (∫θ : ℝ, v t*angular b n θ*test Ψ (t,θ))=
      ∫θ in Ioo (-Real.pi) Real.pi, v t*angular b n θ*test Φ (t,θ) := by
    have E (θ : ℝ) : test Ψ (t,θ)=cutoff θ*test Φ (t,θ)+
        2*deriv cutoff θ*first false Φ (t,θ)+deriv (deriv cutoff) θ*Φ (t,θ) :=
      test_cutoff hΦ cutoff_contDiff t θ
    simp_rw [E]
    exact angular_fold (continuous_const.mul ca)
      ((test_continuous hΦ).comp (continuous_const.prodMk continuous_id))
      (((first_contDiff false hΦ (m:=1) (by norm_num)).continuous).comp
        (continuous_const.prodMk continuous_id))
      (hΦ.continuous.comp (continuous_const.prodMk continuous_id))
      (by intro θ; dsimp only; rw [pa θ]) (test_pullback_periodic hδ ξ hf t)
      (first_pullback_periodic ξ hf t) (pullback_periodic δ ξ f t)
  have R (t : ℝ) : (∫θ : ℝ,g t*angular b n θ*Ψ (t,θ))=
      ∫θ in Ioo (-Real.pi) Real.pi,g t*angular b n θ*Φ (t,θ) := by
    have H := PDELibNextR14.PeriodicCancellation.cutoff_integral
      ((continuous_const.mul ca).mul (hΦ.continuous.comp (continuous_const.prodMk continuous_id)))
      ((show Function.Periodic (fun θ => g t*angular b n θ) (2*Real.pi) from by intro θ; dsimp only; rw [pa θ]).mul (pullback_periodic δ ξ f t))
    convert H using 1
    · apply integral_congr_ae
      filter_upwards [] with θ
      dsimp [Ψ,Φ,chartTest,pullback]
      ring
    · rfl
  simp_rw [L,R] at W
  exact W

end PDELibNextR16.LowWeakPeriod
