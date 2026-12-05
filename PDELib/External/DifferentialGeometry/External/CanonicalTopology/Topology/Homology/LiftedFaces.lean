module

/- PDELib port of qinz1yang/differential-geometry, commit 7a48598d35109aa99d1cc678e2724c213cdf4ff3.
   Import paths and namespaces adapted. See inventory/sources.tsv for public source hashes and credits. -/

public import PDELib.External.DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LiftedSimplex
public import PDELib.External.DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CarrierMaps

@[expose] public section

/-! # The same original face maps on lifted simplex bodies -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace PDELib.External.DifferentialGeometry.Topology

/-- The original barycentric coordinate pushforward as a continuous linear
map on the lifted finite coordinate spaces. -/
def liftedSimplexLinearMap (n m : ℕ) (f : Fin (n + 1) → Fin (m + 1)) :
    liftedSimplexSpace.{u} n →L[ℝ] liftedSimplexSpace.{u} m :=
  (ContinuousLinearEquiv.ulift : liftedSimplexSpace.{u} m ≃L[ℝ] (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap ∘L
    (⟨FunOnFinite.linearMap ℝ ℝ f, FunOnFinite.continuous_linearMap ℝ ℝ f⟩ :
      (Fin (n + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)) ∘L
        (ContinuousLinearEquiv.ulift : liftedSimplexSpace.{u} n ≃L[ℝ] (Fin (n + 1) → ℝ)).toContinuousLinearMap

/-- Its original vertex action is exactly the specified vertex map. -/
theorem liftedSimplexLinearMap_vertex (n m : ℕ) (f : Fin (n + 1) → Fin (m + 1)) (i : Fin (n + 1)) :
    liftedSimplexLinearMap.{u} n m f (liftedSimplexVertex n i) = liftedSimplexVertex m (f i) :=
  congrArg ULift.up (FunOnFinite.linearMap_piSingle ℝ ℝ f i 1)

/-- This same map preserves the actual simplex bodies. -/
theorem liftedSimplexLinearMap_body (n m : ℕ) (f : Fin (n + 1) → Fin (m + 1)) :
    MapsTo (liftedSimplexLinearMap.{u} n m f) (liftedSimplexBody n) (liftedSimplexBody m) := by
  intro x hx
  change (∀ j, 0 ≤ FunOnFinite.linearMap ℝ ℝ f x.down j) ∧
    ∑ j, FunOnFinite.linearMap ℝ ℝ f x.down j = 1
  simp only [FunOnFinite.linearMap_apply_apply]
  exact ⟨fun j => Finset.sum_nonneg fun i _ => hx.1 i,
    (Finset.sum_fiberwise Finset.univ f x.down).trans hx.2⟩

/-- Restriction of the original coordinate map to the original simplex bodies. -/
def liftedSimplexBodyMap (n m : ℕ) (f : Fin (n + 1) → Fin (m + 1)) :
    C(liftedSimplexBody.{u} n, liftedSimplexBody.{u} m) :=
  singularPairRestriction ⟨liftedSimplexLinearMap n m f, (liftedSimplexLinearMap n m f).continuous⟩
    (liftedSimplexLinearMap_body n m f)

/-- Under the exact original homeomorphisms, the body map is the original
barycentric simplex map, including every boundary face. -/
theorem liftedSimplexBodyMap_apply (n m : ℕ) (f : Fin (n + 1) → Fin (m + 1))
    (t : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    liftedSimplexBodyMap.{u} n m f (liftedSimplexHomeomorph.{u} n t) =
      liftedSimplexHomeomorph.{u} m (Convexity.StdSimplex.map f t) := by
  apply Subtype.ext
  apply congrArg ULift.up
  change FunOnFinite.map f (Finsupp.equivFunOnFinite t.weights) =
    Finsupp.equivFunOnFinite (Finsupp.mapDomain f t.weights)
  simp [FunOnFinite.map]

end PDELib.External.DifferentialGeometry.Topology
