module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Compatibility with the original, unguarded extended Lp seminorm

Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 defined `eLpNorm`
without an almost-everywhere strong measurability guard. The migration target
returns infinity on nonmeasurable functions. The definition below retains the
old mathematical quantity explicitly; it is not a replacement for the modern
`MeasureTheory.eLpNorm`. The bridge theorem identifies them on measurable inputs.

The defining expression is reproduced from Mathlib's Apache-2.0 licensed
`Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean` at the original revision.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace PDELib.Compatibility.LegacyLpNorm

variable {α E : Type*} [MeasurableSpace α] [ENorm E]

/-- The extended seminorm used by the original paper environment, including
its values on functions which are not almost everywhere strongly measurable. -/
def legacyRawLpNorm (f : α → E) (p : ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  if p = 0 then 0 else if p = ∞ then eLpNormEssSup f μ else eLpNorm' f p.toReal μ

/-- The original square formula does not require measurability. -/
theorem legacyRawLpNorm_two_pow_eq_lintegral {f : α → E} {μ : Measure α} :
    legacyRawLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simp only [legacyRawLpNorm, OfNat.ofNat_ne_zero, ENNReal.ofNat_ne_top,
    ite_false, ENNReal.toReal_ofNat, eLpNorm']
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The original and modern quantities agree on their measurable mathematical domain. -/
theorem legacyRawLpNorm_eq_eLpNorm [TopologicalSpace E] {f : α → E} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (p : ℝ≥0∞) :
    legacyRawLpNorm f p μ = eLpNorm f p μ := by
  simp only [legacyRawLpNorm, eLpNorm, hf, ite_eq_left]

/-- The original conjunction defining `MemLp` is equivalent to the new predicate. -/
theorem memLp_iff_legacyRawLpNorm [TopologicalSpace E] {f : α → E} {μ : Measure α} {p : ℝ≥0∞} :
    MemLp f p μ ↔ AEStronglyMeasurable f μ ∧ legacyRawLpNorm f p μ < ∞ := by
  constructor
  · intro hf
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [legacyRawLpNorm_eq_eLpNorm hf.aestronglyMeasurable]
    exact hf
  · rintro ⟨hf, hnorm⟩
    rw [legacyRawLpNorm_eq_eLpNorm hf] at hnorm
    exact hnorm

/-- An almost everywhere pointwise extended-norm bound controls the original
raw seminorm, without imposing measurability on either function. -/
theorem raw_le_nnreal_smul_raw
    {ε ε' : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    [TopologicalSpace ε'] [ContinuousENorm ε']
    {f : α → ε} {g : α → ε'} {μ : Measure α} {c : ℝ≥0}
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ (c : ℝ≥0∞) * ‖g x‖ₑ) (p : ℝ≥0∞) :
    legacyRawLpNorm f p μ ≤ (c : ℝ≥0∞) * legacyRawLpNorm g p μ := by
  unfold legacyRawLpNorm
  split_ifs with hp0 hpt
  · simp
  · simpa only [smul_eq_mul] using
      eLpNormEssSup_le_nnreal_smul_eLpNormEssSup_of_ae_le_mul' h
  · simpa only [ENNReal.smul_def, smul_eq_mul] using
      eLpNorm'_le_nnreal_smul_eLpNorm'_of_ae_le_mul' h (ENNReal.toReal_pos hp0 hpt)

/-- The raw seminorm of zero is zero at every exponent. -/
@[simp] theorem raw_zero {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    (p : ℝ≥0∞) (μ : Measure α) : legacyRawLpNorm (0 : α → ε) p μ = 0 := by
  rw [legacyRawLpNorm_eq_eLpNorm aestronglyMeasurable_zero, eLpNorm_zero]

/-- Multiplication by an almost everywhere bounded function controls the raw
seminorm even without a measurability premise for that multiplier. -/
theorem legacyRawLpNorm_mul_le {𝕜 : Type*} [NormedRing 𝕜]
    {P ψ : α → 𝕜} {μ : Measure α} (p : ℝ≥0∞)
    (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C) :
    legacyRawLpNorm (fun x => P x * ψ x) p μ ≤
      legacyRawLpNorm P p μ * ENNReal.ofReal C := by
  have hbound : ∀ᵐ x ∂μ, ‖P x * ψ x‖₊ ≤ C.toNNReal * ‖P x‖₊ := by
    filter_upwards [hC] with x hx
    have hx' : ‖ψ x‖₊ ≤ C.toNNReal := by
      apply NNReal.coe_le_coe.mp
      exact hx.trans (le_max_left C 0)
    exact (nnNorm_mul_le _ _).trans ((mul_le_mul le_rfl hx' zero_le zero_le).trans_eq (mul_comm _ _))
  unfold legacyRawLpNorm
  split_ifs with hp0 hpt
  · simp
  · simpa only [ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal, mul_comm] using
      eLpNormEssSup_le_nnreal_smul_eLpNormEssSup_of_ae_le_mul hbound
  · simpa only [ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal, mul_comm] using
      eLpNorm'_le_nnreal_smul_eLpNorm'_of_ae_le_mul hbound (ENNReal.toReal_pos hp0 hpt)

end PDELib.Compatibility.LegacyLpNorm
