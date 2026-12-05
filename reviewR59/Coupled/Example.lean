import PDELibNextR59.Coupled.DiskBranch

/- Original private PDELib research client. The two physical rows here have
   different, strictly positive off-diagonal coefficients. -/
noncomputable section
open Set Filter
open scoped Topology
open PDELibNextR59.Coupled.Synchronization PDELibNextR59.Coupled.DiskBranch
open PDELibNextR58.DiskProjection (domain)

namespace PDELibNextR59.Checks.Coupled

theorem physicalPair {δ : ℝ} (hδ : 0 < δ) :
    IsDirichletPair (3/4) (2/3) (load δ) (field δ) (field δ) :=
  isDirichletPair _ _ hδ

theorem dominantComparison {u v : ℂ → ℝ} (H : IsDirichletPair (3/4) (2/3) (1:ℝ) u v) :
    EqOn u v (closure domain.region) := pair_eq H (by norm_num) (by norm_num)

theorem balancedComparison {u v : ℂ → ℝ} (H : IsDirichletPair (1/4) (3/4) (1:ℝ) u v) :
    EqOn u v (closure domain.region) := pair_eq H (by norm_num) (by norm_num)

#print axioms PDELibNextR59.Coupled.Synchronization.row
#print axioms PDELibNextR59.Coupled.Synchronization.row_diag
#print axioms PDELibNextR59.Coupled.Synchronization.RowsOn
#print axioms PDELibNextR59.Coupled.Synchronization.difference_equation
#print axioms PDELibNextR59.Coupled.Synchronization.difference_le
#print axioms PDELibNextR59.Coupled.Synchronization.ordered_components
#print axioms PDELibNextR59.Coupled.Synchronization.ordered_at_balance
#print axioms PDELibNextR59.Coupled.Synchronization.synchronized
#print axioms PDELibNextR59.Coupled.DiskBranch.field
#print axioms PDELibNextR59.Coupled.DiskBranch.load
#print axioms PDELibNextR59.Coupled.DiskBranch.IsDirichletPair
#print axioms PDELibNextR59.Coupled.DiskBranch.isDirichletPair
#print axioms PDELibNextR59.Coupled.DiskBranch.pair_eq
#print axioms PDELibNextR59.Coupled.DiskBranch.agrees_with_selected
#print axioms PDELibNextR59.Coupled.DiskBranch.source_away
#print axioms PDELibNextR59.Coupled.DiskBranch.exists_concentrating_pair

theorem twoSolutionsAtOne : ∃ U V : ℂ → ℝ,
    IsDirichletPair (3/4) (2/3) 1 U U ∧ IsDirichletPair (3/4) (2/3) 1 V V ∧
    V 0 < U 0 ∧ ∀ x ∈ domain.region, 0 < U x ∧ 0 < V x :=
  two_pairs_at_load _ _ (by norm_num) (by norm_num)

#print axioms PDELibNextR59.Coupled.LoadMultiplicity.reciprocal_load
#print axioms PDELibNextR59.Coupled.LoadMultiplicity.central_value
#print axioms PDELibNextR59.Coupled.LoadMultiplicity.central_separation
#print axioms PDELibNextR59.Coupled.LoadMultiplicity.two_scales
#print axioms PDELibNextR59.Coupled.DiskBranch.two_pairs_at_load

end PDELibNextR59.Checks.Coupled
