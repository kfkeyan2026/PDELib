module

public import PDELib.Perturbation.ImplicitFunction
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Local Lyapunov–Schmidt reduction in chosen splitting coordinates. -/
public section
open Filter
open scoped Topology ContDiff
namespace PDELib.Perturbation.LyapunovSchmidt
variable {Z X Y W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Given the range and obstruction coordinates of an equation, solve the range
equation and characterize all nearby full zeros by the finite-dimensional reduced equation.
Its derivative includes the correction from eliminating the complementary variable. -/
theorem reduction (F : Z × X → Y) (G : Z × X → W) (z₀ : Z) (x₀ : X)
    (hF : ContDiffAt ℝ 1 F (z₀, x₀)) (hG : DifferentiableAt ℝ G (z₀, x₀))
    (h₀ : F (z₀, x₀) = 0)
    (hX : (fderiv ℝ F (z₀,x₀) ∘L ContinuousLinearMap.inr ℝ Z X).IsInvertible) :
    ∃ w : Z → X, w z₀ = x₀ ∧ ContDiffAt ℝ 1 w z₀ ∧
      (∀ᶠ z in 𝓝 z₀, F (z,w z) = 0) ∧
      (∀ᶠ v in 𝓝 (z₀,x₀), (F v = 0 ∧ G v = 0) ↔
        (w v.1 = v.2 ∧ G (v.1,w v.1) = 0)) ∧
      HasFDerivAt (fun z => G (z,w z))
        ((fderiv ℝ G (z₀,x₀)).comp ((ContinuousLinearMap.id ℝ Z).prod
          (-(fderiv ℝ F (z₀,x₀) ∘L ContinuousLinearMap.inr ℝ Z X).inverse ∘L
            (fderiv ℝ F (z₀,x₀) ∘L ContinuousLinearMap.inl ℝ Z X)))) z₀ := by
  obtain ⟨w, hw, hsolve, hiff, hreg, hder⟩ :=
    PDELib.Perturbation.exists_local_zero_branch hF (by norm_num) h₀ hX
  refine ⟨w, hw, hreg, hsolve, ?_, ?_⟩
  · filter_upwards [hiff] with v hv
    rcases v with ⟨z,x⟩
    change (F (z,x) = 0 ∧ G (z,x) = 0) ↔ w z = x ∧ G (z,w z) = 0
    constructor
    · rintro ⟨hf,hg⟩
      have e : w z = x := hv.mp hf
      exact ⟨e, e ▸ hg⟩
    · rintro ⟨e,hg⟩
      exact ⟨hv.mpr e, e ▸ hg⟩
  · have hg : HasFDerivAt G (fderiv ℝ G (z₀,x₀)) (z₀,w z₀) := hw ▸ hG.hasFDerivAt
    exact hg.comp z₀ ((hasFDerivAt_id z₀).prodMk hder.hasFDerivAt)
end PDELib.Perturbation.LyapunovSchmidt
