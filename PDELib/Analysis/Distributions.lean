module

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Support

/-! Distributional derivatives on an open set and equality of locally integrable
representatives. The weak identity below uses actual integrals and directions. -/
public section
open TopologicalSpace MeasureTheory
open scoped Distributions LineDeriv
namespace PDELib.Analysis.Distributions
export Distribution (delta delta_apply lineDerivCLM ofFun ofFun_apply ofFun_injective)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- Characterization of a weak directional derivative using the genuine Mathlib
distribution associated to each locally integrable function. -/
theorem weak_derivative_iff {μ : Measure E} {u g : E → ℝ}
    (hu : LocallyIntegrableOn u Ω μ) (hg : LocallyIntegrableOn g Ω μ) (v : E) :
    ∂_{v} (ofFun Ω u μ ⊤) = ofFun Ω g μ ⊤ ↔
      ∀ φ : 𝓓(Ω, ℝ),
        (∫ x, (∂_{v} φ) x * u x ∂μ) = -(∫ x, φ x * g x ∂μ) := by
  constructor
  · intro h φ
    have hh := congrArg (fun T : 𝓓'(Ω, ℝ) => T φ) h
    change (∂_{v} (ofFun Ω u μ ⊤)) φ = _ at hh
    rw [Distribution.lineDerivOp_apply_apply, map_neg, ofFun_apply hu, ofFun_apply hg] at hh
    simpa [smul_eq_mul] using neg_eq_iff_eq_neg.mp hh
  · intro h
    ext φ
    rw [Distribution.lineDerivOp_apply_apply, map_neg, ofFun_apply hu, ofFun_apply hg]
    simpa [smul_eq_mul] using neg_eq_iff_eq_neg.mpr (h φ)
end PDELib.Analysis.Distributions
