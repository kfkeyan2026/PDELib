import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
# Source localization for Proposition 2.8 of planar_LE_arxiv_261130

Private research draft, original proof code. Reuses Mathlib real powers and
Bochner integration. The comparison needs no relation between p and q other
than the elementary scale bounds. The common subsequence of coefficient tests
and the remaining Green/flux proof are separate.
-/

open Filter MeasureTheory
open scoped Topology
noncomputable section
namespace PlanarLE.Prop28

theorem source_le_energy {w p : ℝ} (hw : 0 ≤ w) (hp : 0 ≤ p) :
    w ^ p ≤ (1 / 2 : ℝ) ^ p + 2 * w ^ (p + 1) := by
  by_cases h : w ≤ 1 / 2
  · exact (Real.rpow_le_rpow hw h hp).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.rpow_nonneg hw _)))
  · have hw' : 0 < w := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (lt_of_not_ge h)
    rw [Real.rpow_add hw', Real.rpow_one]
    have hb : 1 ≤ 2 * w := by linarith
    have ha := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hw p)
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) p]

theorem exp_error_tends_zero {P p : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hP : ∀ n, 0 ≤ P n) (hscale : ∀ n, P n ≤ 2*p n) :
    Tendsto (fun n => P n * (1 / 2 : ℝ) ^ p n) atTop (𝓝 0) := by
  let c : ℝ := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hp' : Tendsto (fun n => c * p n) atTop atTop := Tendsto.const_mul_atTop hc hp
  have H := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hp').const_mul (2/c)
  have hupper : Tendsto (fun n => (2/c) * ((c*p n) * Real.exp (-(c*p n)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, pow_one, mul_zero] using H
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (hP n) (Real.rpow_nonneg (by norm_num) _)) ?_ hupper
  apply Eventually.of_forall
  intro n
  have hbase : (1 / 2 : ℝ) ^ p n = Real.exp (-(c * p n)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (p n)]
    congr 1
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    dsimp [c]
    ring
  have hcancel : (2 / c) * (c * p n) = 2 * p n := by
    field_simp [hc.ne']
  calc
    _ ≤ (2*p n) * (1 / 2 : ℝ) ^ p n :=
      mul_le_mul_of_nonneg_right (hscale n) (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by rw [hbase, ← mul_assoc, hcancel]

section Integral
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem integral_source_le_energy {w φ : X → ℝ} {p P : ℝ}
    (hp : 0 ≤ p) (hP : 0 ≤ P) (hw : ∀ x, 0 ≤ w x) (hφ : ∀ x, 0 ≤ φ x)
    (hi : Integrable φ μ)
    (hs : Integrable (fun x => φ x * (P * w x ^ p)) μ)
    (he : Integrable (fun x => φ x * (P * w x ^ (p+1))) μ) :
    (∫ x, φ x * (P * w x ^ p) ∂μ) ≤
      (P * (1 / 2 : ℝ) ^ p) * (∫ x, φ x ∂μ) +
      2 * (∫ x, φ x * (P * w x ^ (p+1)) ∂μ) := by
  let A : ℝ := P * (1 / 2 : ℝ) ^ p
  have hA := hi.const_mul A
  have hE := he.const_mul 2
  calc
    _ ≤ ∫ x, A * φ x + 2 * (φ x * (P * w x ^ (p+1))) ∂μ := by
      apply integral_mono_ae hs (hA.add hE)
      apply ae_of_all
      intro x
      calc
        φ x * (P * w x ^ p) ≤ φ x * (P * ((1/2 : ℝ)^p + 2*w x^(p+1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (source_le_energy (hw x) hp) hP) (hφ x)
        _ = A * φ x + 2 * (φ x * (P * w x ^ (p+1))) := by dsimp [A]; ring
    _ = _ := by rw [integral_add hA hE, integral_const_mul, integral_const_mul]

/-- The energy bound controls the total normalized source on a finite domain. -/
theorem eventually_source_mass_le [IsFiniteMeasure μ]
    {w : ℕ → X → ℝ} {P p : ℕ → ℝ} {C : ℝ}
    (hp : Tendsto p atTop atTop) (hp₀ : ∀ n, 0 ≤ p n)
    (hP : ∀ n, 0 ≤ P n) (hscale : ∀ n, P n ≤ 2*p n)
    (hw : ∀ n x, 0 ≤ w n x)
    (hs : ∀ n, Integrable (fun x => P n * w n x ^ p n) μ)
    (he : ∀ n, Integrable (fun x => P n * w n x ^ (p n+1)) μ)
    (hE : ∀ᶠ n in atTop, (∫ x, P n * w n x ^ (p n+1) ∂μ) ≤ C) :
    ∀ᶠ n in atTop, (∫ x, P n * w n x ^ p n ∂μ) ≤ (μ Set.univ).toReal + 2*C := by
  have ht : ∀ᶠ n in atTop, P n * (1 / 2 : ℝ) ^ p n < 1 :=
    (tendsto_order.1 (exp_error_tends_zero hp hP hscale)).2 1 zero_lt_one
  filter_upwards [ht, hE] with n hn hEn
  have hb := integral_source_le_energy (μ := μ) (φ := fun _ => (1 : ℝ))
    (hp₀ n) (hP n) (hw n) (fun _ => zero_le_one) (integrable_const 1)
    (by simpa only [one_mul] using hs n) (by simpa only [one_mul] using he n)
  have hI : (∫ _ : X, (1 : ℝ) ∂μ) = (μ Set.univ).toReal := by
    simp [integral_const, Measure.real, smul_eq_mul]
  simp only [one_mul, hI] at hb
  have herr : P n * (1 / 2 : ℝ) ^ p n * (μ Set.univ).toReal ≤ (μ Set.univ).toReal :=
    mul_le_of_le_one_left ENNReal.toReal_nonneg hn.le
  exact hb.trans (add_le_add herr (mul_le_mul_of_nonneg_left hEn (by norm_num)))

/-- Any nonnegative test whose energy pairing tends to zero has vanishing
source pairing, without use of the local uniform estimate of Lemma 2.7. -/
theorem source_pairing_tends_zero {w : ℕ → X → ℝ} {φ : X → ℝ} {P p : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hp₀ : ∀ n, 0 ≤ p n)
    (hP : ∀ n, 0 ≤ P n) (hscale : ∀ n, P n ≤ 2*p n)
    (hw : ∀ n x, 0 ≤ w n x) (hφ : ∀ x, 0 ≤ φ x)
    (hi : Integrable φ μ)
    (hs : ∀ n, Integrable (fun x => φ x * (P n * w n x ^ p n)) μ)
    (he : ∀ n, Integrable (fun x => φ x * (P n * w n x ^ (p n+1))) μ)
    (hlim : Tendsto (fun n => ∫ x, φ x * (P n * w n x ^ (p n+1)) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, φ x * (P n * w n x ^ p n) ∂μ) atTop (𝓝 0) := by
  have H := ((exp_error_tends_zero hp hP hscale).mul_const (∫ x, φ x ∂μ)).add
    (hlim.const_mul 2)
  have hupper : Tendsto (fun n =>
      (P n * (1 / 2 : ℝ) ^ p n) * (∫ x, φ x ∂μ) +
        2 * (∫ x, φ x * (P n * w n x ^ (p n+1)) ∂μ)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, zero_add] using H
  refine squeeze_zero' (Eventually.of_forall ?_) (Eventually.of_forall ?_) hupper
  · intro n
    exact integral_nonneg (fun x =>
      mul_nonneg (hφ x) (mul_nonneg (hP n) (Real.rpow_nonneg (hw n x) _)))
  · intro n
    exact integral_source_le_energy (hp₀ n) (hP n) (hw n) hφ hi (hs n) (he n)

/-- Use the preceding result with the absolute value of the interpolation
remainder of a continuous test at the finite set of peaks. -/
theorem signed_source_pairing_tends_zero {w : ℕ → X → ℝ} {φ : X → ℝ} {P p : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hp₀ : ∀ n, 0 ≤ p n)
    (hP : ∀ n, 0 ≤ P n) (hscale : ∀ n, P n ≤ 2*p n)
    (hw : ∀ n x, 0 ≤ w n x) (hi : Integrable (fun x => |φ x|) μ)
    (hs : ∀ n, Integrable (fun x => |φ x| * (P n * w n x ^ p n)) μ)
    (he : ∀ n, Integrable (fun x => |φ x| * (P n * w n x ^ (p n+1))) μ)
    (hlim : Tendsto (fun n => ∫ x, |φ x| * (P n * w n x ^ (p n+1)) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => |∫ x, φ x * (P n * w n x ^ p n) ∂μ|) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _
    (source_pairing_tends_zero hp hp₀ hP hscale hw (fun x => abs_nonneg (φ x)) hi hs he hlim)
  apply Eventually.of_forall
  intro n
  calc
    _ ≤ ∫ x, |φ x * (P n * w n x ^ p n)| ∂μ := abs_integral_le_integral_abs
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change |φ x * (P n * w n x ^ p n)| = |φ x| * (P n * w n x ^ p n)
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hP n) (Real.rpow_nonneg (hw n x) _))]

end Integral

/-- Put both families of coefficient tests in one finite box. The same
strictly increasing subsequence works for both families and every peak. -/
theorem common_coefficient_subsequence {k : ℕ} {C : ℝ}
    (a : ℕ → Fin 2 × Fin k → ℝ)
    (ha : ∀ n i, 0 ≤ a n i ∧ a n i ≤ C) :
    ∃ (ρ : ℕ → ℕ) (b : Fin 2 × Fin k → ℝ), StrictMono ρ ∧
      (∀ i, 0 ≤ b i) ∧
      ∀ i, Tendsto (fun n => a (ρ n) i) atTop (𝓝 (b i)) := by
  let K : Set (Fin 2 × Fin k → ℝ) := {b | ∀ i, b i ∈ Set.Icc 0 C}
  have hk : IsCompact K := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hin (n : ℕ) : a n ∈ K := fun i => ha n i
  obtain ⟨b, hb, ρ, hρ, ht⟩ := hk.tendsto_subseq hin
  refine ⟨ρ, b, hρ, fun i => (hb i).1, ?_⟩
  intro i
  have hEval : Continuous (fun v : Fin 2 × Fin k → ℝ => v i) := continuous_apply i
  exact (hEval.continuousAt (x := b)).tendsto.comp ht

theorem harmonic_scale_bounds {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    let P := 2*p*q/(p+q)
    0 ≤ P ∧ P ≤ 2*p ∧ P ≤ 2*q := by
  dsimp
  have hs : 0 < p + q := add_pos hp hq
  refine ⟨by positivity, (div_le_iff₀ hs).2 ?_, (div_le_iff₀ hs).2 ?_⟩
  · nlinarith [sq_nonneg p]
  · nlinarith [sq_nonneg q]

end PlanarLE.Prop28
