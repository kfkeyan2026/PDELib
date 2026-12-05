import PDELibNextR11.Bubble.HighWeakSeries

/-!
# The infinite high Green series satisfies a tensor-test weak equation

Original private PDELib R11 proofs (2026). Both real trigonometric channels are
actual sine/cosine modes. Two justified integrations by parts are performed on
each mode and dominated convergence is applied only to values. The resulting
forcing is the sum of the actual modal test pairings, with an explicit original
physical-source version. Identifying this modal forcing with a full projected
source and proving arbitrary-test density/physical-center removability are
separate obligations. Preserve inherited Mathlib and PDELib author attributions.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace PDELibNextR11.HighWeakTensor
open PDELibNextR10.HighHalfLine
open PDELibNextR10.HighHalfSeries
open PDELibNextR11 HighWeakRadial HighWeakSeries
open PDELibBubble.Jacobi (p cz)

/-- true selects cosine, false selects sine. Both use the actual frequency n. -/
def angular (b : Bool) (n θ : ℝ) : ℝ := if b then Real.cos (n*θ) else Real.sin (n*θ)

def angularSlope (b : Bool) (n θ : ℝ) : ℝ :=
  if b then -Real.sin (n*θ)*n else Real.cos (n*θ)*n

theorem angular_deriv (b : Bool) (n θ : ℝ) :
    HasDerivAt (angular b n) (angularSlope b n θ) θ := by
  cases b
  · change HasDerivAt (fun s => Real.sin (n*s)) (Real.cos (n*θ)*n) θ
    simpa only [id_eq,mul_one] using ((hasDerivAt_id θ).const_mul n).sin
  · change HasDerivAt (fun s => Real.cos (n*s)) (-Real.sin (n*θ)*n) θ
    simpa only [id_eq,mul_one] using ((hasDerivAt_id θ).const_mul n).cos

theorem angular_second_deriv (b : Bool) (n θ : ℝ) :
    HasDerivAt (angularSlope b n) (-n^2*angular b n θ) θ := by
  cases b
  · change HasDerivAt (fun s => Real.cos (n*s)*n) (-n^2*Real.sin (n*θ)) θ
    convert (((hasDerivAt_id θ).const_mul n).cos).mul_const n using 1 <;> dsimp
    ring
  · change HasDerivAt (fun s => -Real.sin (n*s)*n) (-n^2*Real.cos (n*θ)) θ
    convert (((((hasDerivAt_id θ).const_mul n).sin).neg).mul_const n) using 1 <;> dsimp
    ring

theorem angular_second (b : Bool) (n θ : ℝ) :
    deriv (deriv (angular b n)) θ = -n^2*angular b n θ := by
  rw [show deriv (angular b n)=angularSlope b n from funext fun s => (angular_deriv b n s).deriv]
  exact (angular_second_deriv b n θ).deriv

theorem angular_contDiff (b : Bool) (n : ℝ) : ContDiff ℝ 2 (angular b n) := by
  cases b <;> unfold angular <;> dsimp <;> fun_prop

theorem angular_bound (b : Bool) (n θ : ℝ) : |angular b n θ|≤1 := by
  cases b
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

/-- The angular part is integrated by parts on compactly supported C² tests;
there are no implicit endpoint or periodicity assumptions on the test. -/
theorem angular_weak (b : Bool) (n : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hsψ : HasCompactSupport ψ) :
    (∫θ : ℝ, angular b n θ*deriv (deriv ψ) θ)=
      -n^2*(∫θ : ℝ, angular b n θ*ψ θ) := by
  rw [integral_second_transfer (angular_contDiff b n) hψ hsψ]
  simp_rw [angular_second,mul_assoc]
  exact integral_const_mul _ _


/-- The actual Fourier test coefficients decay quadratically. This is an L¹
bound for the genuine second derivative of the test, obtained by integration
by parts; it is useful for radial dominated convergence in source reconstruction. -/
theorem angular_pairing_bound (b : Bool) {n : ℝ} (hn : 0<n) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hsψ : HasCompactSupport ψ) :
    |∫θ : ℝ, angular b n θ*ψ θ|≤(∫θ : ℝ, |deriv (deriv ψ) θ|)/n^2 := by
  have C : ContDiff ℝ 1 (deriv ψ) := hψ.deriv'
  have ci := C.continuous_deriv (by norm_num)
  have I : Integrable (fun θ => angular b n θ*deriv (deriv ψ) θ) :=
    ((angular_contDiff b n).continuous.mul ci).integrable_of_hasCompactSupport hsψ.deriv.deriv.mul_left
  have J : Integrable (fun θ => |deriv (deriv ψ) θ|) :=
    ci.abs.integrable_of_hasCompactSupport hsψ.deriv.deriv.abs
  have A : |∫θ : ℝ, angular b n θ*deriv (deriv ψ) θ|≤∫θ : ℝ, |deriv (deriv ψ) θ| := by
    refine (abs_integral_le_integral_abs).trans ?_
    apply integral_mono I.abs J
    intro θ
    dsimp only
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (angular_bound b n θ) (abs_nonneg _)).trans_eq (one_mul _)
  rw [angular_weak b n hψ hsψ,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg n)] at A
  apply (le_div_iff₀ (sq_pos_of_pos hn)).mpr
  simpa only [mul_comm] using A

private theorem potential_continuous : Continuous p := by
  unfold p;exact continuous_const.sub (cz.pow 2)

private theorem second_continuous {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) :
    Continuous (deriv (deriv η)) := by
  have C : ContDiff ℝ 1 (deriv η) := hη.deriv'
  exact C.continuous_deriv (by norm_num)

/-- The actual single Green mode satisfies the genuine two-coordinate weak
operator identity, after all four integrations are shown integrable. -/
theorem mode_weak (b : Bool) {n : ℝ} (hn : 1<n) (T : ℝ) {g η ψ : ℝ → ℝ}
    (hg : Continuous g) (hη : ContDiff ℝ 2 η) (hψ : ContDiff ℝ 2 ψ)
    (hsη : HasCompactSupport η) (hsψ : HasCompactSupport ψ) :
    (∫z : ℝ × ℝ, (inverse T n g z.1*angular b n z.2)*tensorTest η ψ z ∂cylinderMeasure)=
      (∫t : ℝ, g t*η t)*(∫θ : ℝ, angular b n θ*ψ θ) := by
  let v := inverse T n g
  let a := angular b n
  let A := fun t => deriv (deriv η) t+2*p t*η t
  have cv : Continuous v := inverse_continuous T n hg
  have ca : Continuous a := (angular_contDiff b n).continuous
  have cA : Continuous A := (second_continuous hη).add
    ((continuous_const.mul potential_continuous).mul hη.continuous)
  have sA : HasCompactSupport A := hsη.deriv.deriv.add hsη.mul_left
  have IvA : Integrable (fun t => v t*A t) := (cv.mul cA).integrable_of_hasCompactSupport sA.mul_left
  have Ivη : Integrable (fun t => v t*η t) := (cv.mul hη.continuous).integrable_of_hasCompactSupport hsη.mul_left
  have Iaψ : Integrable (fun θ => a θ*ψ θ) := (ca.mul hψ.continuous).integrable_of_hasCompactSupport hsψ.mul_left
  have Iaψ'' : Integrable (fun θ => a θ*deriv (deriv ψ) θ) :=
    (ca.mul (second_continuous hψ)).integrable_of_hasCompactSupport hsψ.deriv.deriv.mul_left
  have E : (∫t : ℝ, v t*A t)-n^2*(∫t : ℝ, v t*η t)=(∫t : ℝ, g t*η t) := by
    rw [← integral_const_mul,← integral_sub IvA (Ivη.const_mul (n^2))]
    convert inverse_weak hn T hg hη hsη using 1
    congr 1;funext t;dsimp [v,A,radialTest];ring
  calc
    _ = ∫z : ℝ × ℝ, (v z.1*A z.1)*(a z.2*ψ z.2)+
        (v z.1*η z.1)*(a z.2*deriv (deriv ψ) z.2) ∂cylinderMeasure := by
      congr 1;funext z;dsimp [v,a,A,tensorTest];ring
    _ = (∫z : ℝ × ℝ, (v z.1*A z.1)*(a z.2*ψ z.2) ∂cylinderMeasure)+
        (∫z : ℝ × ℝ, (v z.1*η z.1)*(a z.2*deriv (deriv ψ) z.2) ∂cylinderMeasure) :=
      integral_add (IvA.mul_prod Iaψ) (Ivη.mul_prod Iaψ'')
    _ = (∫t : ℝ, v t*A t)*(∫θ : ℝ, a θ*ψ θ)+
        (∫t : ℝ, v t*η t)*(∫θ : ℝ, a θ*deriv (deriv ψ) θ) := by
      exact congrArg₂ (·+·)
        (integral_prod_mul (μ:=volume) (ν:=volume) (fun t => v t*A t) (fun θ => a θ*ψ θ))
        (integral_prod_mul (μ:=volume) (ν:=volume) (fun t => v t*η t) (fun θ => a θ*deriv (deriv ψ) θ))
    _ = (∫t : ℝ, v t*A t)*(∫θ : ℝ, a θ*ψ θ)+
        (∫t : ℝ, v t*η t)*(-n^2*(∫θ : ℝ, a θ*ψ θ)) := by rw [angular_weak b n hψ hsψ]
    _ = _ := by linear_combination (∫θ : ℝ, a θ*ψ θ)*E

/-- Every actual high-frequency channel appears once in the tensor weak sum.
The HasSum conclusion includes convergence of the forcing test pairings. -/
theorem series_weak (b : Bool) {T M : ℝ} {g : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀k, Continuous (g k)) (hb : ∀k t, t≤T → |g k t|≤M)
    {η ψ : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (hψ : ContDiff ℝ 2 ψ)
    (hsη : HasCompactSupport η) (hsψ : HasCompactSupport ψ) (hsub : tsupport η ⊆ Iic T) :
    HasSum (fun k : ℕ => (∫t : ℝ, g k t*η t)*
      (∫θ : ℝ, angular b ((k:ℝ)+2) θ*ψ θ))
      (∫z : ℝ × ℝ, series T g (fun k => angular b ((k:ℝ)+2)) z*tensorTest η ψ z ∂cylinderMeasure) := by
  have H := hasSum_tested_integral hM hg hb
    (fun k θ => angular_bound b ((k:ℝ)+2) θ)
    (fun k => (angular_contDiff b ((k:ℝ)+2)).continuous)
    (tensorTest_continuous hη hψ) (tensorTest_integrable hη hψ hsη hsψ) (tensorTest_support hsub)
  convert H using 1
  funext k
  exact (mode_weak b (by have := Nat.cast_nonneg (α:=ℝ) k;linarith : 1<(k:ℝ)+2)
    T (hg k) hη hψ hsη hsψ).symm

/-- Integrability of the full tested operator is separately recorded, so its
weak equality cannot be an artifact of a nonintegrable Bochner integral. -/
theorem series_test_integrable (b : Bool) {T M : ℝ} {g : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀k, Continuous (g k)) (hb : ∀k t, t≤T → |g k t|≤M)
    {η ψ : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (hψ : ContDiff ℝ 2 ψ)
    (hsη : HasCompactSupport η) (hsψ : HasCompactSupport ψ) (hsub : tsupport η ⊆ Iic T) :
    Integrable (fun z => series T g (fun k => angular b ((k:ℝ)+2)) z*tensorTest η ψ z) cylinderMeasure :=
  tested_integrable hM hg hb (fun k θ => angular_bound b ((k:ℝ)+2) θ)
    (fun k => (angular_contDiff b ((k:ℝ)+2)).continuous)
    (tensorTest_continuous hη hψ) (tensorTest_integrable hη hψ hsη hsψ) (tensorTest_support hsub)

/-- Both real high channels are synthesized together. Their modal forcing
pairings form a convergent series, with the exact tested cylinder PDE as sum. -/
theorem both_series_weak {T M : ℝ} {gc gs : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hgc : ∀k, Continuous (gc k)) (hgs : ∀k, Continuous (gs k))
    (hbc : ∀k t, t≤T → |gc k t|≤M) (hbs : ∀k t, t≤T → |gs k t|≤M)
    {η ψ : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (hψ : ContDiff ℝ 2 ψ)
    (hsη : HasCompactSupport η) (hsψ : HasCompactSupport ψ) (hsub : tsupport η ⊆ Iic T) :
    HasSum (fun k : ℕ =>
      (∫t : ℝ, gc k t*η t)*(∫θ : ℝ, angular true ((k:ℝ)+2) θ*ψ θ)+
      (∫t : ℝ, gs k t*η t)*(∫θ : ℝ, angular false ((k:ℝ)+2) θ*ψ θ))
      (∫z : ℝ × ℝ, (series T gc (fun k => angular true ((k:ℝ)+2)) z+
        series T gs (fun k => angular false ((k:ℝ)+2)) z)*tensorTest η ψ z ∂cylinderMeasure) := by
  have C := series_weak true hM hgc hbc hη hψ hsη hsψ hsub
  have S := series_weak false hM hgs hbs hη hψ hsη hsψ hsub
  convert C.add S using 1
  simp only [add_mul]
  exact (integral_add (series_test_integrable true hM hgc hbc hη hψ hsη hsψ hsub)
    (series_test_integrable false hM hgs hbs hη hψ hsη hsψ hsub))

open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR9.LocalHighMode (coefficients coefficients_continuous coefficient_bound)

/-- Actual frequency family used for physical source extraction. -/
def angularFamily (b : Bool) (k : ℕ) : ℝ → ℝ := angular b ((k:ℝ)+2)

private theorem physical_load_eq (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (b : Bool) (k : ℕ) {η : ℝ → ℝ}
    (hsub : tsupport η ⊆ Iic T) :
    (fun t => coefficients D hδ ξ S hball (angularFamily b) k t*η t)=
      (fun t => angularSource δ ξ (physicalData D (δ^2) ξ S) (angularFamily b k) t*η t) := by
  funext t
  by_cases ht : η t=0
  · simp [ht]
  · unfold coefficients
    rw [angular_agrees D hδ ξ S hball hr (hsub (subset_tsupport η ht)) (angularFamily b k)]

/-- Every original physical modal forcing paired with the compact radial test
is genuinely integrable, independent of the extension away from the domain. -/
theorem physical_load_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (b : Bool) (k : ℕ) {η : ℝ → ℝ}
    (hη : Continuous η) (hsη : HasCompactSupport η) (hsub : tsupport η ⊆ Iic T) :
    Integrable (fun t => angularSource δ ξ (physicalData D (δ^2) ξ S) (angularFamily b k) t*η t) := by
  rw [←physical_load_eq D hδ ξ S hball hr b k hsub]
  exact ((coefficients_continuous D hδ ξ S hball
    (fun k => (angular_contDiff b ((k:ℝ)+2)).continuous) k).mul hη).integrable_of_hasCompactSupport hsη.mul_left

/-- The complete actual physical high inverse series, with both sine and cosine
loads from the SAME original source, obeys the convergent tensor weak identity.
The source is exposed through actual physical angular integrals, not arbitrary
coefficients or a desired PDE assumed as input. -/
theorem physical_both_weak (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {η ψ : ℝ → ℝ}
    (hη : ContDiff ℝ 2 η) (hψ : ContDiff ℝ 2 ψ)
    (hsη : HasCompactSupport η) (hsψ : HasCompactSupport ψ) (hsub : tsupport η ⊆ Iic T) :
    HasSum (fun k : ℕ =>
      (∫t : ℝ, angularSource δ ξ (physicalData D (δ^2) ξ S) (angularFamily true k) t*η t)*
        (∫θ : ℝ, angularFamily true k θ*ψ θ)+
      (∫t : ℝ, angularSource δ ξ (physicalData D (δ^2) ξ S) (angularFamily false k) t*η t)*
        (∫θ : ℝ, angularFamily false k θ*ψ θ))
      (∫z : ℝ × ℝ,
        (series T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) z+
         series T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) z)*
        tensorTest η ψ z ∂cylinderMeasure) := by
  have HC (b : Bool) : ∀ k, Continuous (coefficients D hδ ξ S hball (angularFamily b) k) :=
    coefficients_continuous D hδ ξ S hball (fun k => (angular_contDiff b ((k:ℝ)+2)).continuous)
  have HB (b : Bool) : ∀ k t, t≤T → |coefficients D hδ ξ S hball (angularFamily b) k t|≤2*‖S‖ := by
    intro k t ht
    exact coefficient_bound D hδ ξ S hball hr ht (angularFamily b k)
      (fun θ _ => angular_bound b ((k:ℝ)+2) θ)
  have H := both_series_weak (T:=T) (by positivity : 0≤2*‖S‖) (HC true) (HC false)
    (HB true) (HB false) hη hψ hsη hsψ hsub
  convert H using 1
  funext k
  rw [physical_load_eq D hδ ξ S hball hr true k hsub,
    physical_load_eq D hδ ξ S hball hr false k hsub]
  all_goals rfl

end PDELibNextR11.HighWeakTensor
