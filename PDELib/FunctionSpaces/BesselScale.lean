module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace

/-! Real-order Bessel potential spaces on the whole Euclidean space. -/
@[expose] public section
noncomputable section
open MeasureTheory TemperedDistribution BesselPotentialSpace
open scoped SchwartzMap ENNReal
namespace PDELib.FunctionSpaces.BesselScale
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The Bessel multiplier of order s−t is an isometric isomorphism
between the bundled spaces, including the two Lebesgue endpoints. -/
def shift (s t : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BesselPotentialSpace E F s p ≃ₗᵢ[ℂ] BesselPotentialSpace E F t p :=
  (toLpₗᵢ E F s p).trans (toLpₗᵢ E F t p).symm

theorem shift_toDistr (s t : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : BesselPotentialSpace E F s p) :
    (shift s t p u).toDistr = besselPotential E F (s-t) u.toDistr := by
  simp only [shift, LinearIsometryEquiv.trans_apply, toLpₗᵢ_symm_apply, toLpₗᵢ_apply]
  rw [← u.bessel_toDistr_eq_toLp, besselPotential_besselPotential_apply, sub_eq_add_neg]

theorem shift_norm (s t : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : BesselPotentialSpace E F s p) :
    ‖shift s t p u‖ = ‖u‖ := (shift s t p).norm_map u
end PDELib.FunctionSpaces.BesselScale
