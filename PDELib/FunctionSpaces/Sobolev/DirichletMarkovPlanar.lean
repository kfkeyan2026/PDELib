module

public import PDELib.FunctionSpaces.Sobolev.DirichletMarkov
public import PDELib.FunctionSpaces.Sobolev.PlanarEnergy

/-! The absolute value of a zero-trace planar Dirichlet function.
平面有界开集上的零迹绝对值及梯度能量收缩。 -/
@[expose] public noncomputable section
open Set
namespace PDELib.FunctionSpaces.Sobolev.DirichletMarkovPlanar

/-- On every bounded planar open set the pointwise absolute value belongs
to the zero-trace energy space, with gradient norm bounded by the original. -/
theorem exists_abs {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : H10 hΩ) :
    ∃ v : H10 hΩ, H10.toL2 hΩ v = |H10.toL2 hΩ u| ∧
      ‖DirichletGradient.gradient hΩ v‖ ≤ ‖DirichletGradient.gradient hΩ u‖ := by
  let : CompleteSpace (DirichletGradient.Energy hΩ) := DirichletGradient.planarComplete hΩ hb
  exact DirichletMarkov.exists_abs_of_equiv hΩ hb (DirichletGradient.planarEquiv hΩ hb)
    (fun _ => rfl) u

end PDELib.FunctionSpaces.Sobolev.DirichletMarkovPlanar
