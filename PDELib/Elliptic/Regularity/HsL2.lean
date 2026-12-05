module

public import PDELib.Elliptic.Regularity.WeakDerivatives

/-!
# Whole-space massive elliptic regularity at all real orders in the L² scale

Combines existence, uniqueness, Sobolev gain and Bessel-potential norm estimates
for `1 - Δ` on complex-valued tempered distributions. No boundary regularity or
general Lᵖ multiplier theorem is assumed or asserted.

Extracted from the author's `Regularity213233.lean`; source hashes and
exact extraction records are recorded in the v2 provenance manifest.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap Real Laplacian

namespace PDELib.Elliptic.Regularity

open MeasureTheory TemperedDistribution FourierTransform
open scoped SchwartzMap Laplacian LineDeriv ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact whole-space elliptic regularity at every real Sobolev order. -/
theorem elliptic_memSobolev_iff (s : ℝ) (u : 𝓢'(E, ℂ)) :
    MemSobolev (s + 2) 2 u ↔ MemSobolev s 2 (u - Δ u) :=
  ⟨massiveOperator_memSobolev, fun h => massive_distribution_regularity h u rfl⟩

theorem besselPotential_massiveInverse_comm (s : ℝ) (f : 𝓢'(E, ℂ)) :
    besselPotential E ℂ s (massiveInverse f) =
      massiveInverse (besselPotential E ℂ s f) := by
  rw [besselPotential, massiveInverse,
    fourierMultiplierCLM_fourierMultiplierCLM_apply inverseMassSymbol_growth (by fun_prop),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) inverseMassSymbol_growth]
  apply congrArg (fun g : E → ℂ => fourierMultiplierCLM ℂ g f)
  exact mul_comm _ _

/-- The norm estimate for all real Sobolev orders, stated with actual L²
representatives of the Bessel potentials on both sides. -/
theorem sobolev_gain_norm_estimate (s : ℝ) (f u : 𝓢'(E, ℂ))
    (g : Lp ℂ 2 (volume : Measure E)) (hg : besselPotential E ℂ s f = g)
    (hu : u - Δ u = f) :
    ∃ v : Lp ℂ 2 (volume : Measure E),
      besselPotential E ℂ (s + 2) u = (v : 𝓢'(E, ℂ)) ∧ ‖v‖ ≤ ‖g‖ := by
  have hsolution : u = massiveInverse f := by
    rw [← massiveOperator_eq] at hu
    simpa only [massiveInverse_operator] using congrArg massiveInverse hu
  rw [hsolution, ← besselPotential_besselPotential_apply s 2,
    besselPotential_massiveInverse_comm, hg, besselPotential_two_massiveInverse]
  exact bounded_multiplier_L2_rep besselMassRatio besselMassRatio_growth besselMassRatio_bound g

/-- The H³ step when the source has one square-integrable derivative. -/
theorem h3_of_h1_source {f u : 𝓢'(E, ℂ)} (hf : MemSobolev 1 2 f)
    (hu : u - Δ u = f) : MemSobolev 3 2 u := by
  simpa only [show (1 : ℝ) + 2 = 3 by norm_num] using massive_distribution_regularity hf u hu

/-- An actual weak-derivative consequence of elliptic regularity, without
assuming that the unknown initially has any first or second derivative. -/
theorem l2_solution_has_weak_derivatives (f : Lp ℂ 2 (volume : Measure E))
    (u : 𝓢'(E, ℂ)) (hu : u - Δ u = (f : 𝓢'(E, ℂ))) :
    ∃ v : Lp ℂ 2 (volume : Measure E), u = (v : 𝓢'(E, ℂ)) ∧
      (∀ a : E, ∃ w : Lp ℂ 2 (volume : Measure E),
        ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, φ x * w x) = -(∫ x, lineDeriv ℝ φ x a * v x)) ∧
      (∀ a b : E, ∃ w : Lp ℂ 2 (volume : Measure E),
        (∂_{a} (∂_{b} (v : 𝓢'(E, ℂ)))) = (w : 𝓢'(E, ℂ))) := by
  obtain ⟨⟨v, hv⟩, h1, h2⟩ :=
    H2_weak_derivative_representatives (l2_distributional_solution_memH2 f u hu)
  refine ⟨v, hv, ?_, ?_⟩
  · intro a
    obtain ⟨w, hw⟩ := h1 a
    rw [hv] at hw
    exact ⟨w, fun φ hφ hc => L2_weak_derivative_compact_test hw φ hφ hc⟩
  · intro a b
    obtain ⟨w, hw⟩ := h2 a b
    rw [hv] at hw
    exact ⟨w, hw⟩

end PDELib.Elliptic.Regularity
