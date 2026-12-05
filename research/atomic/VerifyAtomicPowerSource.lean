import AtomicPowerSource

open PlanarLE.Prop28

namespace PlanarLE.Prop28Verification

/-- Two actual distinct real points, with both off-diagonal tests exercised. -/
def realPeaks (i : Fin 2) : ℝ := (i.val : ℝ)

theorem realPeaks_injective : Function.Injective realPeaks := by
  intro i j hij
  apply Fin.ext
  change (i.val : ℝ) = (j.val : ℝ) at hij
  exact_mod_cast hij

theorem real_two_peak_tests :
    peakTest realPeaks 0 0 = 1 ∧ peakTest realPeaks 0 1 = 0 ∧
    peakTest realPeaks 1 0 = 0 ∧ peakTest realPeaks 1 1 = 1 := by
  have h0 : realPeaks 0 = 0 := rfl
  have h1 : realPeaks 1 = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [h0, ite_true] using peakTest_at realPeaks realPeaks_injective 0 0
  · simpa only [h1, (by decide : (0 : Fin 2) ≠ 1), ite_false] using
      peakTest_at realPeaks realPeaks_injective 0 1
  · simpa only [h0, (by decide : (1 : Fin 2) ≠ 0), ite_false] using
      peakTest_at realPeaks realPeaks_injective 1 0
  · simpa only [h1, ite_true] using peakTest_at realPeaks realPeaks_injective 1 1

end PlanarLE.Prop28Verification

#print axioms PlanarLE.Prop28.source_le_energy
#print axioms PlanarLE.Prop28.exp_error_tends_zero
#print axioms PlanarLE.Prop28.integral_source_le_energy
#print axioms PlanarLE.Prop28.eventually_source_mass_le
#print axioms PlanarLE.Prop28.source_pairing_tends_zero
#print axioms PlanarLE.Prop28.signed_source_pairing_tends_zero
#print axioms PlanarLE.Prop28.common_coefficient_subsequence
#print axioms PlanarLE.Prop28.harmonic_scale_bounds
#print axioms PlanarLE.Prop28.peakTest
#print axioms PlanarLE.Prop28.peakTest_nonneg
#print axioms PlanarLE.Prop28.peakTest_le_one
#print axioms PlanarLE.Prop28.peakTest_at
#print axioms PlanarLE.Prop28.peakInterpolant
#print axioms PlanarLE.Prop28.peakInterpolant_at
#print axioms PlanarLE.Prop28.densityPairing
#print axioms PlanarLE.Prop28.powerDensity
#print axioms PlanarLE.Prop28.exists_atomic_power_source_subsequence
#print axioms PlanarLE.Prop28Verification.realPeaks
#print axioms PlanarLE.Prop28Verification.realPeaks_injective
#print axioms PlanarLE.Prop28Verification.real_two_peak_tests
