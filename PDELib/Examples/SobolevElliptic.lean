module

public import PDELib.FunctionSpaces.Sobolev.Embedding
public import PDELib.Elliptic.Regularity.HsL2

/-! Small clients of the Sobolev and elliptic regularity interfaces.
The source in the elliptic example is an arbitrary L² function, not just zero.
Sobolev 与椭圆正则性接口示例；源项允许任意 L² 函数。
-/

@[expose] public noncomputable section
open MeasureTheory TemperedDistribution
open scoped SchwartzMap Laplacian LineDeriv ContDiff ENNReal

namespace PDELib.Examples

/-- The familiar three-dimensional L⁶ estimate, with the inherited Sobolev constant. -/
theorem smooth_compact_L6_estimate
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    eLpNorm u 6 volume ≤
      ENNReal.ofReal (FunctionSpaces.Sobolev.Embedding.CGns 3 2) *
        eLpNorm (fderiv ℝ u) 2 volume := by
  have h := FunctionSpaces.Sobolev.Embedding.sobolev_smooth
    (d := 3) (p := 2) (by norm_num) (by norm_num) hu hc
  norm_num at h ⊢
  exact h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- One call combines a genuine solution, H² regularity, a quantitative estimate,
actual weak derivatives and uniqueness among all tempered solutions. -/
theorem l2_massive_solution_package (f : Lp ℂ 2 (volume : Measure E)) :
    ∃ u : 𝓢'(E, ℂ),
      u - Δ u = (f : 𝓢'(E, ℂ)) ∧
      MemSobolev 2 2 u ∧
      (∃ g : Lp ℂ 2 (volume : Measure E),
        besselPotential E ℂ 2 u = (g : 𝓢'(E, ℂ)) ∧ ‖g‖ ≤ ‖f‖) ∧
      (∃ v : Lp ℂ 2 (volume : Measure E), u = (v : 𝓢'(E, ℂ)) ∧
        ∀ a : E, ∃ w : Lp ℂ 2 (volume : Measure E),
          ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            (∫ x, φ x * w x) = -(∫ x, lineDeriv ℝ φ x a * v x)) ∧
      ∀ z : 𝓢'(E, ℂ), z - Δ z = (f : 𝓢'(E, ℂ)) → z = u := by
  obtain ⟨u, hu, huniq⟩ := Elliptic.Regularity.massive_distribution_unique_solution
    (f : 𝓢'(E, ℂ))
  refine ⟨u, hu, Elliptic.Regularity.l2_distributional_solution_memH2 f u hu,
    Elliptic.Regularity.l2_source_h2_estimate f u hu, ?_, huniq⟩
  obtain ⟨v, hv, hfirst, _⟩ := Elliptic.Regularity.l2_solution_has_weak_derivatives f u hu
  exact ⟨v, hv, hfirst⟩

end PDELib.Examples
