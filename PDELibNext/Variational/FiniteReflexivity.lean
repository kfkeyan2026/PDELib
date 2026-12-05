module

public import PDELibNext.Variational.ReflexiveWeakCompactness
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # 有限维赋范空间的自反性 / Reflexivity of finite-dimensional normed spaces
The natural embedding is isometric by Hahn–Banach. Equality of the two finite
dimensions then gives surjectivity, independently of the choice of norm. -/
public section
namespace PDELib.Variational.Reflexive
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem strongDual_finrank (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Module.finrank ℝ (StrongDual ℝ E) = Module.finrank ℝ E := by
  let e : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E := LinearMap.toContinuousLinearMap
  simpa only [Subspace.dual_finrank_eq] using e.finrank_eq.symm

/-- Every finite-dimensional real normed space is reflexive in the canonical bidual sense. -/
theorem finiteDimensional_reflexive [FiniteDimensional ℝ E] : IsReflexive E := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (NormedSpace.inclusionInDoubleDual ℝ E).toLinearMap) ?_).mp
    (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ).injective
  rw [strongDual_finrank, strongDual_finrank]

end PDELib.Variational.Reflexive
