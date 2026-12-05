import PDELibNextR32.Bubble.LogDefect

/-!
# Original physical moment orthogonality of the actual logarithmic PDE defect

Original private R32 proofs by OpenAI Codex /root. This uses the actual support
of the original R28 moment weights and the proved inner cancellation of the
R32 PDE defect. No orthogonality assumption is added. Moment tests are distinct
from energy tests by the cutoff Jacobi fields; zero physical moments do not
assert that the PDE defect is zero. Retain all inherited PDELib, Mathlib and
DifferentialGeometry authors and license notices. Personal research use only.
-/
noncomputable section
open MeasureTheory
namespace PDELibNextR32.LogDefectMoments
open PDELibNextR28.BubbleMomentModes (weight)
open PDELibNextR28.EnergyJacobi (coefficient)
open PDELibNextR31.LogJacobi (basis)
open LogDefect (defect source)

/-- The actual source error lies outside the support of every original moment test. -/
theorem weight_defect_zero {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ z : ℂ) (i j : Fin 3) : weight δ ξ i z*defect δ T ξ j z=0 := by
  by_cases hz : ‖z-ξ‖<δ*Real.exp 1
  · rw [LogDefect.defect_zero_inner hδ hT ξ j hz,mul_zero]
  · rw [PDELibNextR28.BubbleMomentModes.weight_outer hδ ξ i (le_of_not_gt hz),zero_mul]

theorem weight_defect_integrable {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (i j : Fin 3) : Integrable (fun z => weight δ ξ i z*defect δ T ξ j z) := by
  simp_rw [weight_defect_zero hδ hT]
  exact integrable_zero _ _ _

/-- Exact physical source-moment orthogonality, derived from the PDE cancellation. -/
theorem defect_moment_zero {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (i j : Fin 3) : (∫ z,weight δ ξ i z*defect δ T ξ j z)=0 := by
  simp_rw [weight_defect_zero hδ hT]
  exact integral_zero _ _

/-- The actual negative-Laplacian source and actual potential term have equal
original weighted moments. This does not remove the finite energy residual. -/
theorem laplace_source_moment {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (i j : Fin 3) :
    (∫ z,weight δ ξ i z*source δ T ξ j z)=
      ∫ z,weight δ ξ i z*(coefficient δ ξ z*basis δ T ξ j z) := by
  apply integral_congr_ae
  filter_upwards [] with z
  have h := weight_defect_zero hδ hT ξ z i j
  unfold LogDefect.defect at h
  nlinarith

end PDELibNextR32.LogDefectMoments
