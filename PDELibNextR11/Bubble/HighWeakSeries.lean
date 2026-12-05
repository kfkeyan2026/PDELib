import PDELibNextR11.Bubble.HighWeakRadial
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Distribution testing of the actual infinite high Green series

Original private PDELib R11 proofs (2026). Integration, rather than second
pointwise differentiation, is passed through the actual R10 value series.
The tests are genuine C² compactly supported tensor tests on the logarithmic
cylinder. The forcing is characterized through its mode pairings; reconstruction
of an arbitrary original angular source and passage through the physical center
remain separately stated obligations. Mathlib dominated convergence and Fubini
are reused with their recorded authors; inherited PDELib provenance is retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace PDELibNextR11.HighWeakSeries
open PDELibNextR10.HighHalfLine
open PDELibNextR10.HighHalfSeries
open PDELibNextR9.HighModeSeries (summable_majorant)
open PDELibNextR11.HighWeakRadial
open PDELibBubble.Jacobi (p cz)

/-- Actual integration measure on the two real cylinder coordinates. -/
abbrev cylinderMeasure := (volume : Measure ℝ).prod (volume : Measure ℝ)

private theorem weighted_hasSum {T M : ℝ} {g angular : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀k, Continuous (g k)) (hb : ∀k t, t≤T → |g k t|≤M)
    (ha : ∀k θ, |angular k θ|≤1) {χ : ℝ × ℝ → ℝ}
    (hsub : Function.support χ ⊆ cylinder T) (z : ℝ × ℝ) :
    HasSum (fun k => modeTerm T g angular k z*χ z) (series T g angular z*χ z) := by
  by_cases hz : χ z=0
  · simp [hz]
  · exact (summable_terms hM hg hb ha (hsub hz)).hasSum.mul_right (χ z)

/-- The tested infinite series is really integrable, including when the
unprocessed coefficient functions grow outside the permitted cylinder. -/
theorem tested_integrable {T M : ℝ} {g angular : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀k, Continuous (g k)) (hb : ∀k t, t≤T → |g k t|≤M)
    (ha : ∀k θ, |angular k θ|≤1) (hac : ∀k, Continuous (angular k))
    {χ : ℝ × ℝ → ℝ} (hχ : Continuous χ) (hi : Integrable χ cylinderMeasure)
    (hsub : Function.support χ ⊆ cylinder T) :
    Integrable (fun z => series T g angular z*χ z) cylinderMeasure := by
  have HM : AEStronglyMeasurable (fun z => series T g angular z*χ z) cylinderMeasure := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f:=fun N z => ∑ k∈Finset.range N, modeTerm T g angular k z*χ z)
    · intro N
      exact (continuous_finsetSum _ (fun k _ => (modeTerm_continuous T hg hac k).mul hχ)).aestronglyMeasurable
    · filter_upwards [] with z
      exact (weighted_hasSum hM hg hb ha hsub z).tendsto_sum_nat
  apply (hi.norm.const_mul (∑' k : ℕ,12*M/((k:ℝ)+2)^2)).mono' HM
  filter_upwards [] with z
  by_cases hz : χ z=0
  · simp [hz]
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (series_bound hM hg hb ha (hsub hz)) (norm_nonneg _)

/-- Dominated convergence for the actual whole infinite Green value series.
No convergence of first or second derivative series is used. -/
theorem hasSum_tested_integral {T M : ℝ} {g angular : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀k, Continuous (g k)) (hb : ∀k t, t≤T → |g k t|≤M)
    (ha : ∀k θ, |angular k θ|≤1) (hac : ∀k, Continuous (angular k))
    {χ : ℝ × ℝ → ℝ} (hχ : Continuous χ) (hi : Integrable χ cylinderMeasure)
    (hsub : Function.support χ ⊆ cylinder T) :
    HasSum (fun k => ∫z, modeTerm T g angular k z*χ z ∂cylinderMeasure)
      (∫z, series T g angular z*χ z ∂cylinderMeasure) := by
  apply hasSum_integral_of_dominated_convergence
    (fun (k : ℕ) z => (12*M/((k:ℝ)+2)^2)*‖χ z‖)
  · intro k
    exact ((modeTerm_continuous T hg hac k).mul hχ).aestronglyMeasurable
  · intro k
    filter_upwards [] with z
    by_cases hz : χ z=0
    · simp [hz]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (modeTerm_bound hM hg hb ha k (hsub hz)) (norm_nonneg _)
  · filter_upwards [] with z
    exact (summable_majorant M).mul_right ‖χ z‖
  · simp_rw [tsum_mul_right]
    exact hi.norm.const_mul _
  · filter_upwards [] with z
    exact weighted_hasSum hM hg hb ha hsub z

/-- The adjoint cylinder operator applied to a genuine tensor test. -/
def tensorTest (η ψ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (deriv (deriv η) z.1+2*p z.1*η z.1)*ψ z.2+η z.1*deriv (deriv ψ) z.2

private theorem test_deriv_continuous {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) :
    Continuous (deriv (deriv η)) := by
  have C : ContDiff ℝ 1 (deriv η) := hη.deriv'
  exact C.continuous_deriv (by norm_num)

private theorem potential_continuous : Continuous p := by
  unfold p;exact continuous_const.sub (cz.pow 2)

theorem tensorTest_continuous {η ψ : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (hψ : ContDiff ℝ 2 ψ) :
    Continuous (tensorTest η ψ) := by
  exact (((test_deriv_continuous hη).add ((continuous_const.mul potential_continuous).mul hη.continuous)).comp
    continuous_fst).mul (hψ.continuous.comp continuous_snd) |>.add
      ((hη.continuous.comp continuous_fst).mul ((test_deriv_continuous hψ).comp continuous_snd))

theorem tensorTest_integrable {η ψ : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (hψ : ContDiff ℝ 2 ψ)
    (hsη : HasCompactSupport η) (hsψ : HasCompactSupport ψ) :
    Integrable (tensorTest η ψ) cylinderMeasure := by
  have Iη := hη.continuous.integrable_of_hasCompactSupport hsη (μ:=volume)
  have Iψ := hψ.continuous.integrable_of_hasCompactSupport hsψ (μ:=volume)
  have Iη'' := (test_deriv_continuous hη).integrable_of_hasCompactSupport hsη.deriv.deriv (μ:=volume)
  have Iψ'' := (test_deriv_continuous hψ).integrable_of_hasCompactSupport hsψ.deriv.deriv (μ:=volume)
  have IP : Integrable (fun t => 2*p t*η t) :=
    ((continuous_const.mul potential_continuous).mul hη.continuous).integrable_of_hasCompactSupport hsη.mul_left
  exact ((Iη''.add IP).mul_prod Iψ).add (Iη.mul_prod Iψ'')

theorem tensorTest_support {T : ℝ} {η ψ : ℝ → ℝ} (hs : tsupport η ⊆ Iic T) :
    Function.support (tensorTest η ψ) ⊆ cylinder T := by
  intro z hz
  by_contra H
  have hnot : z.1∉tsupport η := fun h => H (hs h)
  have hzero := image_eq_zero_of_notMem_tsupport hnot
  have hd : z.1∉tsupport (deriv η) := fun h => hnot (tsupport_deriv_subset h)
  have hdd := deriv_of_notMem_tsupport hd
  exact hz (by simp [tensorTest,hzero,hdd])

end PDELibNextR11.HighWeakSeries
