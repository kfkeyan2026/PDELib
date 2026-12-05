module

public import PDELib.FunctionSpaces.Sobolev.PlanarCompactness
public import PDELib.FunctionSpaces.Sobolev.PlanarEnergy
public import PDELib.Examples.SubcriticalPowerDomain

/-! # Planar semilinear Dirichlet problem at every finite superlinear exponent
对任意非空有界平面开集和任意有限实数 p>1，构造幂次方程的非零弱解。
能量指数 q=p+1，与高维模块的记号相同。 -/
@[expose] public noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ENNReal
open PDELib.FunctionSpaces.Sobolev PDELib.Variational
namespace PDELib.Examples
set_option maxHeartbeats 1000000
/-- A nonzero planar H¹₀ weak solution for every finite superlinear power,
tested against every zero-boundary energy function, with positive energy balance. -/
theorem exists_planar_power_dirichlet {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    {q : ℝ} (hq : 2 < q) : HasSubcriticalDirichletSolution hΩ q := by
  have hq1 : 1 ≤ q := by linarith
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq1⟩
  let : CompleteSpace (DirichletGradient.Energy hΩ) := DirichletGradient.planarComplete hΩ hb
  exact power_solution_of_compact_value hΩ hne hq (DirichletGradient.planarEquiv hΩ hb)
    (DirichletGradient.planar_form hΩ hb) (H10.planarInclusion hΩ hb hq1)
    (H10.isCompactOperator_planarInclusion hΩ hb hq1)
    (H10.planarInclusion_injective hΩ hb hq1) (H10.planarInclusion_ae hΩ hb hq1)

end PDELib.Examples
