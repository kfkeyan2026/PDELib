module

public import PDELib.Analysis.WeakCompactness

/-! A bounded approximate Riesz representation has a bounded exact representative.
This exercises the weak-limit theorem for arbitrary data, rather than a zero sequence. -/

public section
open Filter InnerProductSpace
open scoped Topology

namespace PDELib.Examples

theorem exact_representative_of_bounded_approximation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : H →L[ℝ] ℝ) (u : ℕ → H) {C : ℝ} (hbound : ∀ n, ‖u n‖ ≤ C)
    (happrox : ∀ v, Tendsto (fun n => inner ℝ (u n) v) atTop (𝓝 (L v))) :
    ∃ g : H, ‖g‖ ≤ C ∧ toDual ℝ H g = L := by
  obtain ⟨g, hg, hscalar⟩ :=
    Analysis.WeakCompactness.exists_weak_limit_preserving_scalar_limits u hbound
  refine ⟨g, hg, ?_⟩
  ext v
  exact hscalar v (L v) (happrox v)

end PDELib.Examples
