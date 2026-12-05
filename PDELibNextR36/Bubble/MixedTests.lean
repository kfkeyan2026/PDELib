import PDELibNextR36.Bubble.MixedGram

/-!
# Original moments and uniform amplitude of the wider logarithmic tests

Original private PDELib R36 proofs by OpenAI Codex (contributor mixed_matrix_r36).
The wider plateau does not change any of the three original physical moments.
These actual identities retain the old weights and normalization. Preserve all
inherited author and license notices. Personal research use only.
-/
noncomputable section
open MeasureTheory
namespace PDELibNextR36.MixedTests
open MixedGram
open PDELibNextR28.BubbleMomentModes (jacobi weight gram)

theorem test_abs_le {δ : ℝ} (hδ : 0<δ) (T : ℝ) (ξ : ℂ) (i : Fin 3) (z : ℂ) :
    |test δ T ξ i z|≤1 := by
  have hc := PDELibNextR31.LogCutoff.cutoff_nonneg (2*(δ*Real.exp 1)) T ξ z
  rw [test,abs_mul,abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left
    (PDELibNextR28.BubbleMomentDomain.jacobi_abs_le hδ ξ i z) hc).trans
    (by simpa only [mul_one] using (PDELibNextR31.LogCutoff.cutoff_le_one
      (2*(δ*Real.exp 1)) T ξ z))

theorem weight_test {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (i j : Fin 3) (z : ℂ) : weight δ ξ i z*test δ T ξ j z=weight δ ξ i z*jacobi δ ξ j z := by
  by_cases hz : ‖z-ξ‖≤δ*Real.exp 1
  · have hp : ‖z-ξ‖≤2*(δ*Real.exp 1) := by have he := Real.exp_pos (1:ℝ); nlinarith
    have hc := PDELibNextR31.LogCutoff.cutoff_one (by positivity : 0<2*(δ*Real.exp 1)) hT ξ hp
    simp only [test,hc,one_mul]
  · simp only [PDELibNextR28.BubbleMomentModes.weight_outer hδ ξ i (le_of_not_ge hz),zero_mul]

theorem original_moments {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (i j : Fin 3) : (∫z,weight δ ξ i z*test δ T ξ j z)=if i=j then gram i else 0 := by
  simp_rw [weight_test hδ hT]
  exact PDELibNextR28.BubbleMomentModes.actual_gram hδ ξ i j

end PDELibNextR36.MixedTests
