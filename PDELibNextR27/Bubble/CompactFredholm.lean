import PDELibNextR27.Bubble.CompactClosedRange
import PDELibNextR27.Bubble.CompactCokernel
import PDELibNextR27.Bubble.FredholmSolver

/-!
# Fredholm structure of a real compact perturbation

Original private PDELib R27 proof by OpenAI Codex /root. This assembles the
actual compactness-derived range and dimension theorems, then directly reuses
Mathlib's FredholmPackage construction (see FredholmSolver for author credits).
No invertibility, closed range, or finite-codimension premise is supplied.
All constants and complements are for the single operator in the statement.
-/
noncomputable section
namespace PDELibNextR27.CompactFredholm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem isFredholm (K : E →L[ℝ] E) (hK : IsCompactOperator K) :
    (1-K).IsFredholm := by
  have hr := CompactClosedRange.isClosed_range K hK
  let := CompactClosedRange.finiteDimensional_kernel K hK
  let := CompactCokernel.finiteDimensional_cokernel K hK hr
  exact {
    isStrictMap := FredholmSolver.strictMap_of_closedRange (1-K) hr
    isClosed_range := hr
    finite_ker := inferInstance
    finite_coker := inferInstance
    closedComplemented_ker := Submodule.ClosedComplemented.of_finiteDimensional _ }

end PDELibNextR27.CompactFredholm
