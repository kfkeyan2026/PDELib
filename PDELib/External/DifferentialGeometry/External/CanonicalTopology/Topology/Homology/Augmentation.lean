module

/- PDELib port of qinz1yang/differential-geometry, commit 7a48598d35109aa99d1cc678e2724c213cdf4ff3.
   Import paths and namespaces adapted. See inventory/sources.tsv for public source hashes and credits. -/

public import PDELib.External.DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexBoundary

@[expose] public section

/-! # Explicit augmentation of the original integral singular chains -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Module
open scoped Simplicial

universe u

namespace PDELib.External.DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

/-- Sum of the actual integer coefficients in degree zero. -/
def integralSingularAugmentation : (integralSingularChains X).X 0 →ₗ[ℤ] ℤ :=
  (integralSingularChainBasis 0 X).constr (M' := ℤ) ℕ (fun _ => 1)

/-- Every original coefficient-one vertex has augmentation one. -/
theorem integralSingularAugmentation_simplex (σ : integralSingularSimplex 0 X) :
    integralSingularAugmentation (integralSimplexChain 0 σ) = 1 := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 0 X).constr_basis ℕ _ σ

/-- The actual boundary has zero augmentation in degree zero. -/
theorem integralSingularAugmentation_boundary :
    integralSingularAugmentation.comp ((integralSingularChains X).d 1 0).hom = 0 := by
  apply (integralSingularChainBasis 1 X).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  change integralSingularAugmentation ((integralSingularChains X).d 1 0
    (integralSimplexChain 1 σ)) = 0
  rw [integralSimplexChain_boundary_one, map_sub,
    integralSingularAugmentation_simplex, integralSingularAugmentation_simplex, sub_self]

end PDELib.External.DifferentialGeometry.Topology
