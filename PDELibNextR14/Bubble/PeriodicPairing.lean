import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Two-window integration of actual periodic angular pairings

Original private PDELib R14 proof by OpenAI Codex, 2026. The integral over the
real angle line is folded by a proved translation and interval decomposition.
No cutoff-error cancellation is assumed. Mathlib authorship and inherited
private-use notices are retained; for the commissioning researcher's use only.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR14.PeriodicPairing

/-- Compact angular weights give genuine integrability, before folding. -/
theorem weighted_integrable {a b : ℝ} {w F : ℝ → ℝ}
    (hw : Continuous w) (hF : Continuous F) (hs : tsupport w ⊆ Icc a b) :
    Integrable (fun θ => w θ*F θ) := by
  have hc : HasCompactSupport w := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  exact (hw.mul hF).integrable_of_hasCompactSupport hc.mul_right

/-- A continuous weight supported in two adjacent periods, whose two translates
sum to `c`, gives exactly `c` times the genuine one-period integral. -/
theorem fold {a L c : ℝ} (hL : 0 < L) {w F : ℝ → ℝ}
    (hw : Continuous w) (hF : Continuous F)
    (hs : tsupport w ⊆ Icc a (a + 2*L))
    (hper : Function.Periodic F L)
    (hpair : ∀ θ ∈ Icc a (a+L), w θ+w (θ+L)=c) :
    (∫ θ : ℝ, w θ*F θ) = c*(∫ θ in Ioo a (a+L), F θ) := by
  have H : Continuous (fun θ => w θ*F θ) := hw.mul hF
  have R : (∫ θ : ℝ, w θ*F θ)=∫ θ in a..a+2*L, w θ*F θ := by
    rw [intervalIntegral.integral_of_le (by linarith), ←integral_Icc_eq_integral_Ioc]
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
    intro x hx
    have hz : w x=0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))
    rw [hz,zero_mul]
  have A : (∫ θ in a+L..a+2*L, w θ*F θ)=
      ∫ θ in a..a+L, w (θ+L)*F θ := by
    calc
      _ = ∫ θ in a..a+L, w (θ+L)*F (θ+L) := by
        convert (intervalIntegral.integral_comp_add_right (a:=a) (b:=a+L)
          (fun u => w u*F u) L).symm using 1; congr 1; ring
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro θ _
        exact congrArg (fun v => w (θ+L)*v) (hper θ)
  have Hs : Continuous (fun θ => w (θ+L)*F θ) := (hw.comp (continuous_id.add continuous_const)).mul hF
  rw [R, ←intervalIntegral.integral_add_adjacent_intervals
    (H.intervalIntegrable a (a+L)) (H.intervalIntegrable (a+L) (a+2*L)), A,
    ←intervalIntegral.integral_add (H.intervalIntegrable a (a+L))
      (Hs.intervalIntegrable a (a+L))]
  calc
    _ = ∫ θ in a..a+L, c*F θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      have hc := hpair θ (by simpa only [uIcc_of_le (show a≤a+L by linarith)] using hθ)
      change w θ*F θ+w (θ+L)*F θ=c*F θ
      rw [←add_mul,hc]
    _ = c*(∫ θ in Ioo a (a+L), F θ) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le (by linarith),
        integral_Ioc_eq_integral_Ioo]

end PDELibNextR14.PeriodicPairing
