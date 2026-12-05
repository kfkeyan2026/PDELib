module

/- PDELib port of qinz1yang/differential-geometry, commit 7a48598d35109aa99d1cc678e2724c213cdf4ff3.
   Import paths and namespaces adapted. See inventory/sources.tsv for public source hashes and credits. -/

public import PDELib.External.DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexMaps
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

/-! # Actual affine singular simplices and their original faces -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u

namespace PDELib.External.DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual barycentric affine simplex with the specified ordered vertices. -/
def affineSimplexMap {ι : Type*} [Fintype ι] (v : ι → E) : C(Convexity.StdSimplex ℝ ι, E) :=
  ⟨fun t => ∑ i, t.weights i • v i,
    continuous_finsetSum _ (fun i _ =>
      (Convexity.StdSimplex.continuous_weights_apply ℝ i).smul continuous_const)⟩

/-- Its original barycentric vertex evaluates to the specified vertex. -/
theorem affineSimplexMap_vertex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) (i : ι) : affineSimplexMap v (Convexity.StdSimplex.single i) = v i := by
  simp [affineSimplexMap, Finsupp.single_apply]

/-- Every point of the actual affine simplex lies in the convex hull of
its original vertices. -/
theorem affineSimplexMap_mem_convexHull {ι : Type*} [Fintype ι] (v : ι → E)
    (t : Convexity.StdSimplex ℝ ι) : affineSimplexMap v t ∈ convexHull ℝ (range v) :=
  (convex_convexHull ℝ (range v)).sum_mem (fun i _ => t.weights_nonneg i) (by simp)
    (fun i _ => subset_convexHull ℝ (range v) ⟨i, rfl⟩)

/-- The affine simplex respects the original barycentric pushforward for
every map of its finite vertex sets. -/
theorem affineSimplexMap_map {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → κ) (v : κ → E) (t : Convexity.StdSimplex ℝ ι) :
    affineSimplexMap v (Convexity.StdSimplex.map f t) = affineSimplexMap (v ∘ f) t := by
  classical
  change (∑ j, (t.map f).weights j • v j) = ∑ i, t.weights i • v (f i)
  rw [Convexity.StdSimplex.weights_map,
    ← Finsupp.sum_fintype _ (fun i (r : ℝ) => r • v i) (by simp),
    ← Finsupp.sum_fintype _ (fun i (r : ℝ) => r • v (f i)) (by simp)]
  exact Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

/-- The same affine map as an original singular simplex. -/
def affineSingularSimplex (n : ℕ) (v : Fin (n + 1) → E) : integralSingularSimplex n E :=
  (integralSingularSimplexEquiv n E).symm (affineSimplexMap v)

/-- Its original ordered face deletes exactly that same vertex. -/
theorem affineSingularSimplex_face (n : ℕ) (v : Fin (n + 2) → E) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of E)).δ i (affineSingularSimplex (n + 1) v) =
      affineSingularSimplex n (v ∘ i.succAbove) := by
  apply (integralSingularSimplexEquiv n E).injective
  apply ContinuousMap.ext
  intro t
  change (TopCat.of E).toSSetObjEquiv _ ((TopCat.toSSet.obj (TopCat.of E)).δ i
    (affineSingularSimplex (n + 1) v)) t = _
  rw [TopCat.toSSetObjEquiv_δ_apply]
  change integralSingularSimplexEquiv (n + 1) E
    ((integralSingularSimplexEquiv (n + 1) E).symm (affineSimplexMap v))
      (Convexity.StdSimplex.map i.succAbove t) =
    integralSingularSimplexEquiv n E ((integralSingularSimplexEquiv n E).symm
      (affineSimplexMap (v ∘ i.succAbove))) t
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact affineSimplexMap_map i.succAbove v t

end PDELib.External.DifferentialGeometry.Topology
