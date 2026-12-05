module

public import PDELib.Examples.NonnegativeDirichlet
public import PDELib.FunctionSpaces.Sobolev.PlanarCompactness
public import PDELib.FunctionSpaces.Sobolev.PlanarEnergy
public import PDELib.FunctionSpaces.Sobolev.DirichletMarkovPlanar

/-! # Planar nonnegative Dirichlet solutions at the least path peak / 平面非负山路解
Every finite superquadratic potential power in dimension two admits a nonzero,
nonnegative weak solution at the least maximum of the physical energy. -/
@[expose] public section
open Set MeasureTheory
open PDELib.FunctionSpaces.Sobolev

namespace PDELib.Examples

/-- A nontrivial almost-everywhere nonnegative minimax solution on any nonempty
bounded planar open set, for every real potential exponent q>2. -/
theorem exists_planar_nonnegative_dirichlet_mountainPass {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) {q : ℝ} (hq : 2 < q) :
    HasNonnegativeDirichletMountainPass hΩ q := by
  have hq1 : 1 ≤ q := by linarith
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq1⟩
  let : CompleteSpace (DirichletGradient.Energy hΩ) := DirichletGradient.planarComplete hΩ hb
  exact nonnegative_mountainPass_of_inclusion hΩ hne hq (DirichletGradient.planarEquiv hΩ hb)
    (DirichletGradient.planar_form hΩ hb) (H10.planarInclusion hΩ hb hq1)
    (H10.isCompactOperator_planarInclusion hΩ hb hq1) (H10.planarInclusion_injective hΩ hb hq1)
    (H10.planarInclusion_ae hΩ hb hq1) (DirichletMarkovPlanar.exists_abs hΩ hb)

end PDELib.Examples
