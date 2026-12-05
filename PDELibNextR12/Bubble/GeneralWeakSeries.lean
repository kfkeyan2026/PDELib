import PDELibNextR12.Bubble.GeneralWeakMode

/-!
# The infinite Green inverse against arbitrary compact C² cylinder tests

Original private PDELib R12 proofs, 2026. The value-series convergence and true
mode equations are combined by dominated convergence. The test is an arbitrary
two-variable function, not a tensor or a presumed tensor approximation.
Inherited Mathlib/PDELib attribution and private-use restrictions are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR12.GeneralWeakSeries
open PDELibNextR12 GeneralWeakTest
open PDELibNextR11 HighWeakSeries HighWeakTensor
open PDELibNextR10.HighHalfSeries

/-- All derivatives in the adjoint test stay inside the original test support. -/
theorem test_support {Φ : ℝ × ℝ → ℝ} {T : ℝ}
    (hs : tsupport Φ ⊆ cylinder T) : Function.support (test Φ) ⊆ cylinder T :=
  fun _ hz => hs (test_tsupport_subset Φ (subset_tsupport _ hz))

theorem series_test_integrable (b : Bool) {T M : ℝ} {g : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀k, Continuous (g k)) (hb : ∀k t, t≤T → |g k t|≤M)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hs : HasCompactSupport Φ)
    (hsub : tsupport Φ ⊆ cylinder T) :
    Integrable (fun z => series T g (angularFamily b) z*test Φ z) cylinderMeasure :=
  tested_integrable hM hg hb (fun k θ => angular_bound b ((k:ℝ)+2) θ)
    (fun k => (HighWeakTensor.angular_contDiff b ((k:ℝ)+2)).continuous)
    (test_continuous hΦ) ((test_continuous hΦ).integrable_of_hasCompactSupport (test_compact hs))
    (test_support hsub)

/-- No product decomposition of the two-variable test is used. -/
theorem series_weak (b : Bool) {T M : ℝ} {g : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀k, Continuous (g k)) (hb : ∀k t, t≤T → |g k t|≤M)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hs : HasCompactSupport Φ)
    (hsub : tsupport Φ ⊆ cylinder T) :
    HasSum (fun k : ℕ => ∫z : ℝ × ℝ,
      g k z.1*angularFamily b k z.2*Φ z ∂cylinderMeasure)
      (∫z : ℝ × ℝ, series T g (angularFamily b) z*test Φ z ∂cylinderMeasure) := by
  have H := hasSum_tested_integral hM hg hb
    (fun k θ => angular_bound b ((k:ℝ)+2) θ)
    (fun k => (HighWeakTensor.angular_contDiff b ((k:ℝ)+2)).continuous)
    (test_continuous hΦ) ((test_continuous hΦ).integrable_of_hasCompactSupport (test_compact hs))
    (test_support hsub)
  convert H using 1
  · funext k
    exact (GeneralWeakMode.mode_weak b (by have := Nat.cast_nonneg (α:=ℝ) k;linarith : 1<(k:ℝ)+2)
      T (hg k) hΦ hs).symm
  · rfl

theorem both_series_weak {T M : ℝ} {gc gs : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hgc : ∀k, Continuous (gc k)) (hgs : ∀k, Continuous (gs k))
    (hbc : ∀k t, t≤T → |gc k t|≤M) (hbs : ∀k t, t≤T → |gs k t|≤M)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hs : HasCompactSupport Φ)
    (hsub : tsupport Φ ⊆ cylinder T) :
    HasSum (fun k : ℕ =>
      (∫z : ℝ × ℝ, gc k z.1*angularFamily true k z.2*Φ z ∂cylinderMeasure)+
      (∫z : ℝ × ℝ, gs k z.1*angularFamily false k z.2*Φ z ∂cylinderMeasure))
      (∫z : ℝ × ℝ,
        (series T gc (angularFamily true) z+series T gs (angularFamily false) z)*test Φ z
        ∂cylinderMeasure) := by
  have H := (series_weak true hM hgc hbc hΦ hs hsub).add
    (series_weak false hM hgs hbs hΦ hs hsub)
  convert H using 1
  simp only [add_mul]
  exact integral_add (series_test_integrable true hM hgc hbc hΦ hs hsub)
    (series_test_integrable false hM hgs hbs hΦ hs hsub)

end PDELibNextR12.GeneralWeakSeries
