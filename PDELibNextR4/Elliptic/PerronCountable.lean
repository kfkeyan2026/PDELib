module
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # A countable subfamily realizes strict pointwise lower bounds
The open hypographs form an open cover in X × ℝ. Its Lindelöf subcover
provides one sequence working simultaneously at every point of X. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace PDELib.Elliptic.DomainPerron

theorem countable_lower_family {X ι : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [Nonempty ι] (u : ι → X → ℝ) (hu : ∀ i, Continuous (u i)) :
    ∃ k : ℕ → ι, ∀ (x : X) (t : ℝ) (i : ι), t < u i x → ∃ n, t < u (k n) x := by
  let U : ι → Set (X × ℝ) := fun i => {p | p.2 < u i p.1}
  have hU (i : ι) : IsOpen (U i) := isOpen_lt continuous_snd ((hu i).comp continuous_fst)
  have hL : IsLindelof (⋃ i, U i) := HereditarilyLindelofSpace.isLindelof _
  obtain ⟨k,hk⟩ := hL.indexed_countable_subcover U hU Subset.rfl
  refine ⟨k,fun x t i h => ?_⟩
  have ha : (x,t) ∈ ⋃ j, U j := mem_iUnion.mpr ⟨i,h⟩
  exact mem_iUnion.mp (hk ha)

end PDELib.Elliptic.DomainPerron
