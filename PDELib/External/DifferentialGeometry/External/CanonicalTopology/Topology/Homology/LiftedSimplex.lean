module

/- PDELib port of qinz1yang/differential-geometry, commit 7a48598d35109aa99d1cc678e2724c213cdf4ff3.
   Import paths and namespaces adapted. See inventory/sources.tsv for public source hashes and credits. -/

public import PDELib.External.DifferentialGeometry.External.CanonicalTopology.Topology.Homology.AffineNaturality
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

@[expose] public section

/-! # The actual standard simplex in the singular chain universe -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace PDELib.External.DifferentialGeometry.Topology

/-- The standard finite coordinate space, lifted only to the target universe. -/
abbrev liftedSimplexSpace (n : ℕ) := ULift.{u} (Fin (n + 1) → ℝ)

/-- The actual barycentric simplex as a convex subset of that lifted space. -/
def liftedSimplexBody (n : ℕ) : Set (liftedSimplexSpace.{u} n) :=
  {x | (∀ i, 0 ≤ x.down i) ∧ ∑ i, x.down i = 1}

/-- Its original ordered vertices, with only the universe lift added. -/
def liftedSimplexVertex (n : ℕ) (i : Fin (n + 1)) : liftedSimplexSpace.{u} n :=
  ULift.up (Pi.single i 1)

/-- The lifted body is convex for the original real scalar action. -/
theorem convex_liftedSimplexBody (n : ℕ) : Convex ℝ (liftedSimplexBody.{u} n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  change (∑ i, (a * x.down i + b * y.down i)) = 1
  simpa [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2] using hab

/-- Each lifted original vertex belongs to the same lifted body. -/
theorem liftedSimplexVertex_mem (n : ℕ) (i : Fin (n + 1)) :
    liftedSimplexVertex.{u} n i ∈ liftedSimplexBody n := by
  constructor
  · intro j
    by_cases h : j = i <;> simp [liftedSimplexVertex, h]
  · simp [liftedSimplexVertex, Pi.single_apply]

/-- The actual original standard simplex and this body have exactly the
same points, parameters and topology, modulo the universe lift. -/
def liftedSimplexHomeomorph (n : ℕ) :
    Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ liftedSimplexBody.{u} n where
  toFun t := ⟨ULift.up (t.weights : Fin (n + 1) → ℝ),
    fun i => t.weights_nonneg i, by simp⟩
  invFun t := {
    weights := Finsupp.equivFunOnFinite.symm t.val.down
    nonneg := fun i => t.property.1 i
    total := by simpa [Finsupp.sum_fintype] using t.property.2 }
  left_inv _ := by ext; rfl
  right_inv _ := rfl
  continuous_toFun := ((Homeomorph.ulift.symm.continuous).comp
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous).subtype_mk _
  continuous_invFun := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
    ((Homeomorph.ulift.continuous).comp continuous_subtype_val)

/-- The original affine simplex on these vertices is exactly the lifted
identity parametrization of the same standard simplex. -/
theorem affineSimplexMap_liftedSimplexVertex (n : ℕ) (t : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    affineSimplexMap (liftedSimplexVertex.{u} n) t = ULift.up (t.weights : Fin (n + 1) → ℝ) := by
  apply (ULift.moduleEquiv : liftedSimplexSpace.{u} n ≃ₗ[ℝ] (Fin (n + 1) → ℝ)).injective
  change (ULift.moduleEquiv : liftedSimplexSpace.{u} n ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (∑ i, t.weights i • liftedSimplexVertex n i) = (t.weights : Fin (n + 1) → ℝ)
  rw [map_sum]
  simp only [map_smul]
  funext j
  simp [Finset.sum_apply, liftedSimplexVertex, Pi.single_apply]

/-- The original universal affine simplex chain lies in that same body. -/
theorem liftedSimplexChain_mem (n : ℕ) :
    affineSingularChain n (liftedSimplexVertex.{u} n) ∈ affineSingularChainsIn n (liftedSimplexBody n) :=
  affineSingularChain_mem n _ _ (liftedSimplexVertex_mem.{u} n)

end PDELib.External.DifferentialGeometry.Topology
