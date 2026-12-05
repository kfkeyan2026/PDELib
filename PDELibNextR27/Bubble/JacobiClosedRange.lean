import PDELibNextR27.Bubble.CompactClosedRange
import PDELibNextR26.Bubble.JacobiAlternative

/-!
# Closed range at resonance for the actual Dirichlet Jacobi operator

Original private PDELib R27 proofs by OpenAI Codex /resonant_closed_r27.
We apply the proved real compact-perturbation theorem to the actual R26 Poisson
operator composed with multiplication by the continuous potential. The R26
operator is identified with the original weak PDE and its zero boundary trace.
There is no nonresonance or small-potential hypothesis. Constants here may depend
on the fixed domain and fixed potential; concentrating uniformity is not asserted.
-/
noncomputable section
open Set
namespace PDELibNextR27.JacobiClosedRange
open PDELibNextR7.MovingProjection
open PDELibNextR26.JacobiOperator

/-- The actual Jacobi range is closed for every fixed continuous potential. -/
theorem isClosed_range (D : Domain) (V : C(closure D.region,ℝ)) :
    IsClosed (Set.range (jacobi D V)) :=
  CompactClosedRange.isClosed_range (potential D V)
    (PDELibNextR26.JacobiAlternative.potential_compact D V)

/-- The actual Jacobi linear range is a closed submodule. -/
theorem isClosed_range_submodule (D : Domain) (V : C(closure D.region,ℝ)) :
    IsClosed ((jacobi D V).range : Set C(closure D.region,ℝ)) :=
  isClosed_range D V

/-- A genuine bounded-below estimate on any closed subspace avoiding the
actual homogeneous weak-Dirichlet kernel. -/
theorem bounded_below (D : Domain) (V : C(closure D.region,ℝ))
    (P : Submodule ℝ C(closure D.region,ℝ)) (hP : IsClosed (P : Set C(closure D.region,ℝ)))
    (hker : ∀u∈P, IsJacobiSolution D V 0 u → u=0) :
    ∃ c : ℝ, 0<c ∧ ∀u : P, c*‖u‖ ≤ ‖jacobi D V u‖ := by
  apply CompactClosedRange.bounded_below (potential D V)
    (PDELibNextR26.JacobiAlternative.potential_compact D V) P hP
  intro u hu hzero
  exact hker u hu ((mem_kernel_iff D V u).mp hzero)

end PDELibNextR27.JacobiClosedRange
