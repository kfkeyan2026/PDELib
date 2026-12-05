import PDELibNextR12.Bubble.GeneralWeakSeries
import PDELibNextR11.Bubble.PhysicalWeakTensor

/-!
# Actual source reconstruction for arbitrary two-variable C² tests

Original private PDELib R12 proofs, 2026. The angular second derivative of the
actual test supplies an integrable radial majorant. Fourier completeness and
Fubini identify the modal forcing with the original high source integral; no
tensor decomposition, convergence assumption, or desired PDE is supplied.
Inherited Mathlib and PDELib attribution and private-use notices are preserved.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR12.GeneralWeakSource
open PDELibNextR12 GeneralWeakTest GeneralWeakSeries
open PDELibNextR11 HighWeakSeries HighWeakTensor PhysicalWeakSource PhysicalWeakTensor
open PDELibNextR8.FourierSource
open PDELibNextR10.HighHalfSeries

/-- Actual space-time integrability of every source mode against the test. -/
theorem modal_integrable (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (b : Bool) (k : ℕ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : Continuous Φ) (hs : HasCompactSupport Φ) :
    Integrable (fun z : ℝ × ℝ => angularSource δ ξ F (angularFamily b k) z.1*
      angularFamily b k z.2*Φ z) cylinderMeasure := by
  have C := (((angularSource_continuous δ ξ F.continuous
    (HighWeakTensor.angular_contDiff b ((k:ℝ)+2)).continuous).comp continuous_fst).mul
    ((HighWeakTensor.angular_contDiff b ((k:ℝ)+2)).continuous.comp continuous_snd) |>.mul hΦ)
  exact C.integrable_of_hasCompactSupport hs.mul_left

theorem paired_integrable (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (k : ℕ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : Continuous Φ) (hs : HasCompactSupport Φ) :
    Integrable (fun t => testedMode δ ξ F (fun θ => Φ (t,θ)) k t) := by
  have I := (modal_integrable δ ξ F true k hΦ hs).integral_prod_left.add
    (modal_integrable δ ξ F false k hΦ hs).integral_prod_left
  simpa only [testedMode,mul_assoc,integral_const_mul,Pi.add_def] using I

theorem paired_bound {δ T M : ℝ} (ξ : ℂ) (F : C(ℂ,ℝ))
    (hM : 0≤M) (hb : ∀b k t, t≤T → |angularSource δ ξ F (angularFamily b k) t|≤M)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hs : HasCompactSupport Φ)
    (hsub : tsupport Φ ⊆ cylinder T) (k : ℕ) (t : ℝ) :
    |testedMode δ ξ F (fun θ => Φ (t,θ)) k t|≤
      (2*M/((k:ℝ)+2)^2)*(∫θ : ℝ, |second false Φ (t,θ)|) := by
  by_cases ht : t≤T
  · have H := testedMode_bound ξ F hM hb (GeneralWeakTest.angular_contDiff hΦ t)
      (angular_compact hs t) k ht
    simp_rw [←second_false hΦ t] at H
    exact H.trans_eq (by ring)
  · have E : (fun θ => Φ (t,θ))=(fun _ => (0:ℝ)) := by
      funext θ
      by_contra H
      exact ht (hsub (subset_tsupport Φ H))
    rw [E]
    simp only [testedMode,mul_zero,integral_zero,add_zero]
    have B : 0≤∫θ : ℝ, |second false Φ (t,θ)| := integral_nonneg fun _ => abs_nonneg _
    positivity

private theorem summable_scalar (M : ℝ) : Summable (fun k : ℕ => 2*M/((k:ℝ)+2)^2) := by
  convert PDELibNextR9.HighModeSeries.summable_majorant (M/6) using 1
  funext k;ring

/-- The complete modal source series equals the actual spatial high-source
pairing for a nonseparated C² compact test. -/
theorem source_hasSum {δ T M : ℝ} (ξ : ℂ) (F : C(ℂ,ℝ))
    (hM : 0≤M) (hb : ∀b k t, t≤T → |angularSource δ ξ F (angularFamily b k) t|≤M)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hs : HasCompactSupport Φ)
    (hsub : tsupport Φ ⊆ cylinder T)
    (hchart : tsupport Φ ⊆ {z : ℝ × ℝ | z.2∈Ioo (-Real.pi) Real.pi}) :
    HasSum (fun k : ℕ =>
      (∫z : ℝ × ℝ, angularSource δ ξ F (angularFamily true k) z.1*
        angularFamily true k z.2*Φ z ∂cylinderMeasure)+
      (∫z : ℝ × ℝ, angularSource δ ξ F (angularFamily false k) z.1*
        angularFamily false k z.2*Φ z ∂cylinderMeasure))
      (∫z : ℝ × ℝ, highSource δ ξ F z.1 z.2*Φ z ∂cylinderMeasure) := by
  have I₂ : Integrable (second false Φ) cylinderMeasure :=
    (second_continuous false hΦ).integrable_of_hasCompactSupport (second_compact false hs)
  have I : Integrable (fun t => ∫θ : ℝ, |second false Φ (t,θ)|) := by
    simpa only [Real.norm_eq_abs] using I₂.integral_norm_prod_left
  have H : HasSum (fun k : ℕ => ∫t : ℝ, testedMode δ ξ F (fun θ => Φ (t,θ)) k t)
      (∫t : ℝ, ∫θ : ℝ, highSource δ ξ F t θ*Φ (t,θ)) := by
    apply hasSum_integral_of_dominated_convergence
      (fun (k : ℕ) t => (2*M/((k:ℝ)+2)^2)*(∫θ : ℝ, |second false Φ (t,θ)|))
    · intro k
      exact (paired_integrable δ ξ F k hΦ.continuous hs).aestronglyMeasurable
    · intro k
      filter_upwards [] with t
      simpa only [Real.norm_eq_abs] using paired_bound ξ F hM hb hΦ hs hsub k t
    · filter_upwards [] with t
      exact (summable_scalar M).mul_right _
    · simp_rw [tsum_mul_right]
      exact I.const_mul _
    · filter_upwards [] with t
      exact angular_hasSum δ ξ F t (GeneralWeakTest.angular_contDiff hΦ t).continuous
        (fun θ hθ => hchart (angular_tsupport Φ t hθ))
  have IS : Integrable (fun z : ℝ × ℝ => highSource δ ξ F z.1 z.2*Φ z) cylinderMeasure :=
    ((highSource_continuous δ ξ F).mul hΦ.continuous).integrable_of_hasCompactSupport hs.mul_left
  convert H using 1
  · funext k
    rw [integral_prod _ (modal_integrable δ ξ F true k hΦ.continuous hs),
      integral_prod _ (modal_integrable δ ξ F false k hΦ.continuous hs)]
    simp_rw [mul_assoc,integral_const_mul]
    exact (integral_add
      (by simpa only [mul_assoc,integral_const_mul] using
        (modal_integrable δ ξ F true k hΦ.continuous hs).integral_prod_left)
      (by simpa only [mul_assoc,integral_const_mul] using
        (modal_integrable δ ξ F false k hΦ.continuous hs).integral_prod_left)).symm
  · exact integral_prod _ IS

end PDELibNextR12.GeneralWeakSource
