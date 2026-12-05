import PDELibNextR11.Bubble.PhysicalWeakChart
import PDELibNextR11.Bubble.FourierRealHigh
import PDELibNextR11.Bubble.HighWeakTensor

/-!
# Actual high-source reconstruction under radial and angular tests

Original private PDELib R11 proofs, 2026. The physical source is reconstructed
in angular L², tested with a compact C² chart function, and then integrated in
radius. The radial interchange is proved with the genuine O(n⁻²) angular test
moments, not with decay of the physical source coefficients or an assumed PDE.
Mathlib's Fourier basis and dominated convergence are reused with attribution.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR11.PhysicalWeakSource
open FourierReconstruction FourierRealHigh PhysicalWeakChart HighWeakTensor
open PDELibNextR8.FourierSource

/-- The actual high source, with mean and both first harmonics subtracted. -/
def highSource (δ : ℝ) (ξ : ℂ) (F : ℂ → ℝ) (t θ : ℝ) : ℝ :=
  (δ*Real.exp t)^2*F (circlePoint δ ξ t θ) -
    (angularSource δ ξ F (fun _ => 1) t/2 +
      angularSource δ ξ F Real.cos t*Real.cos θ+
      angularSource δ ξ F Real.sin t*Real.sin θ)

theorem realHigh_eq (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t θ : ℝ) :
    realHigh δ ξ F t (θ:FourierReconstruction.Angle)=highSource δ ξ F t θ := by
  rw [realHigh_coe]
  simp only [highSource,cosine,sine,Int.cast_zero,zero_mul,Real.cos_zero,
    Int.cast_one,one_mul]

theorem highSource_continuous (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) :
    Continuous (fun z : ℝ × ℝ => highSource δ ξ F z.1 z.2) := by
  have c0 := angularSource_continuous δ ξ F.continuous (continuous_const (y:=(1:ℝ)))
  have cc := angularSource_continuous δ ξ F.continuous Real.continuous_cos
  have cs := angularSource_continuous δ ξ F.continuous Real.continuous_sin
  unfold highSource circlePoint
  fun_prop

/-- The actual tested source is integrable in both cylinder coordinates; the
distribution integral below is therefore not a totalized divergent integral. -/
theorem source_test_integrable (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ))
    {η ψ : ℝ → ℝ} (hη : Continuous η) (hψ : Continuous ψ)
    (hsη : HasCompactSupport η) (hsψ : HasCompactSupport ψ) :
    Integrable (fun z : ℝ × ℝ => highSource δ ξ F z.1 z.2*ψ z.2*η z.1)
      HighWeakSeries.cylinderMeasure := by
  apply (((highSource_continuous δ ξ F).mul (hψ.comp continuous_snd)).mul
    (hη.comp continuous_fst)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hsη.isCompact.prod hsψ.isCompact)
  intro z hz
  have H : η z.1≠0 ∧ ψ z.2≠0 := by
    constructor <;> intro h <;> apply hz <;> simp [h]
  exact ⟨subset_tsupport η H.1,subset_tsupport ψ H.2⟩

/-- Fourier reconstruction tested against a genuine compact chart test, now in
ordinary real Lebesgue measure, with the circle normalization cancelled. -/
theorem angular_hasSum (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hchart : tsupport ψ ⊆ Ioo (-Real.pi) Real.pi) :
    HasSum (fun k : ℕ =>
      angularSource δ ξ F (angularFamily true k) t*(∫θ : ℝ, angularFamily true k θ*ψ θ)+
      angularSource δ ξ F (angularFamily false k) t*(∫θ : ℝ, angularFamily false k θ*ψ θ))
      (∫θ : ℝ, highSource δ ξ F t θ*ψ θ) := by
  have H := (real_high_test δ ξ F t (circleTest hψ hchart)).mul_left (2*Real.pi)
  simp_rw [haar_pairing _ hψ hchart,cosineReal_coe,sineReal_coe,realHigh_eq] at H
  have hp : 2*Real.pi≠0 := by positivity
  convert H using 1
  · funext k
    have ac : angularFamily true k = fun θ => Real.cos (((k:ℝ)+2)*θ) := by
      funext θ;rfl
    have asi : angularFamily false k = fun θ => Real.sin (((k:ℝ)+2)*θ) := by
      funext θ;rfl
    simp only [ac,asi,cosine,sine,Int.cast_add,Int.cast_natCast,Int.cast_ofNat]
    field_simp
  · field_simp

/-- Paired source coefficient tested angularly at the actual frequency k+2. -/
def testedMode (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (ψ : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  angularSource δ ξ F (angularFamily true k) t*(∫θ : ℝ, angularFamily true k θ*ψ θ)+
  angularSource δ ξ F (angularFamily false k) t*(∫θ : ℝ, angularFamily false k θ*ψ θ)

theorem testedMode_continuous (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (ψ : ℝ → ℝ) (k : ℕ) :
    Continuous (testedMode δ ξ F ψ k) := by
  exact ((angularSource_continuous δ ξ F.continuous
    (angular_contDiff true ((k:ℝ)+2)).continuous).mul continuous_const).add
    ((angularSource_continuous δ ξ F.continuous
      (angular_contDiff false ((k:ℝ)+2)).continuous).mul continuous_const)

/-- The summable bound comes from derivatives of the test, uniformly in all
physical source frequencies and all allowed radii. -/
theorem testedMode_bound {δ T M : ℝ} (ξ : ℂ) (F : C(ℂ,ℝ))
    (hM : 0≤M) (hb : ∀b k t, t≤T → |angularSource δ ξ F (angularFamily b k) t|≤M)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hsψ : HasCompactSupport ψ)
    (k : ℕ) {t : ℝ} (ht : t≤T) :
    |testedMode δ ξ F ψ k t|≤
      (2*M*(∫θ : ℝ, |deriv (deriv ψ) θ|))/((k:ℝ)+2)^2 := by
  have H (b : Bool) :
      |angularSource δ ξ F (angularFamily b k) t*(∫θ : ℝ, angularFamily b k θ*ψ θ)|≤
        M*((∫θ : ℝ, |deriv (deriv ψ) θ|)/((k:ℝ)+2)^2) := by
    rw [abs_mul]
    exact mul_le_mul (hb b k t ht)
      (angular_pairing_bound b (by positivity) hψ hsψ) (abs_nonneg _) hM
  exact (abs_add_le _ _).trans ((add_le_add (H true) (H false)).trans_eq (by ring))

private theorem summable_test_majorant (M B : ℝ) :
    Summable (fun k : ℕ => (2*M*B)/((k:ℝ)+2)^2) := by
  convert PDELibNextR9.HighModeSeries.summable_majorant (M*B/6) using 1
  funext k
  ring

/-- Genuine radial integration of the reconstructed high source. All
domination is derived from the source norm and the C² angular test. -/
theorem radial_hasSum {δ T M : ℝ} (ξ : ℂ) (F : C(ℂ,ℝ))
    (hM : 0≤M) (hb : ∀b k t, t≤T → |angularSource δ ξ F (angularFamily b k) t|≤M)
    {η ψ : ℝ → ℝ} (hη : Continuous η) (hψ : ContDiff ℝ 2 ψ)
    (hsη : HasCompactSupport η) (hsψ : HasCompactSupport ψ)
    (hsub : tsupport η ⊆ Iic T) (hchart : tsupport ψ ⊆ Ioo (-Real.pi) Real.pi) :
    HasSum (fun k : ℕ => ∫t : ℝ, testedMode δ ξ F ψ k t*η t)
      (∫t : ℝ, (∫θ : ℝ, highSource δ ξ F t θ*ψ θ)*η t) := by
  apply hasSum_integral_of_dominated_convergence
    (fun (k : ℕ) t => ((2*M*(∫θ : ℝ, |deriv (deriv ψ) θ|))/((k:ℝ)+2)^2)*‖η t‖)
  · intro k
    exact ((testedMode_continuous δ ξ F ψ k).mul hη).aestronglyMeasurable
  · intro k
    filter_upwards [] with t
    by_cases hz : η t=0
    · simp [hz]
    · rw [norm_mul,Real.norm_eq_abs (testedMode δ ξ F ψ k t)]
      exact mul_le_mul_of_nonneg_right (testedMode_bound ξ F hM hb hψ hsψ k
        (hsub (subset_tsupport η hz))) (norm_nonneg _)
  · filter_upwards [] with t
    exact (summable_test_majorant M _).mul_right ‖η t‖
  · simp_rw [tsum_mul_right]
    exact (hη.integrable_of_hasCompactSupport hsη).norm.const_mul _
  · filter_upwards [] with t
    exact (angular_hasSum δ ξ F t hψ.continuous hchart).mul_right (η t)

end PDELibNextR11.PhysicalWeakSource
