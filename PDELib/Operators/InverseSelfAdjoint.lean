module

/- Extracted from the migrated LE1010/Solutions/PaperNext37/InverseSelfAdjoint.lean.
Original author rights retained; see inventory/sources.tsv. -/
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

namespace PDELib.Operators.InverseSelfAdjoint
open Set
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded injective self-adjoint operator has dense range. -/
theorem dense_range_of_selfAdjoint_injective (B : H →L[ℝ] H)
    (hB : IsSelfAdjoint B) (hi : Function.Injective B) : Dense (B.range : Set H) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [← Submodule.orthogonal_orthogonal_eq_closure, B.orthogonal_range]
  have hb : B.adjoint = B := hB
  rw [hb, LinearMap.ker_eq_bot.mpr hi, Submodule.bot_orthogonal_eq_top]

/-- The inverse graph of an actual bounded injective self-adjoint map is
densely defined and self-adjoint as a native unbounded LinearPMap. Neither
dense domain nor self-adjointness of the inverse is an assumption. -/
theorem inverse_graph_dense_selfAdjoint (A : H →ₗ.[ℝ] H) (B : H →L[ℝ] H)
    (hB : IsSelfAdjoint B) (hi : Function.Injective B)
    (hgraph : ∀ u f : H, (u, f) ∈ A.graph ↔ u = B f) :
    Dense (A.domain : Set H) ∧ IsSelfAdjoint A := by
  have hdom : A.domain = B.range := by
    ext u
    rw [LinearPMap.mem_domain_iff]
    simp only [hgraph, LinearMap.mem_range, ContinuousLinearMap.coe_coe, eq_comm]
  have hd : Dense (A.domain : Set H) := hdom ▸ dense_range_of_selfAdjoint_injective B hB hi
  refine ⟨hd, LinearPMap.isSelfAdjoint_def.mpr ?_⟩
  apply LinearPMap.eq_of_eq_graph
  rw [A.adjoint_graph_eq_graph_adjoint hd]
  ext z
  obtain ⟨u, f⟩ := z
  rw [Submodule.mem_adjoint_iff, hgraph]
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB
  constructor
  · intro h
    apply ext_inner_left ℝ
    intro v
    exact (sub_eq_zero.mp (h (B v) v ((hgraph _ _).mpr rfl))).trans (hs v f)
  · rintro rfl a b hab
    dsimp only
    rw [(hgraph _ _).mp hab]
    exact sub_eq_zero.mpr (hs b f).symm

end PDELib.Operators.InverseSelfAdjoint
