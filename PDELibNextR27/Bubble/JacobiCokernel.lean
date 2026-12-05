import PDELibNextR27.Bubble.CompactCokernel
import PDELibNextR27.Bubble.ClosedRangeCompatibility
import PDELibNextR27.Bubble.JacobiClosedRange

/-!
# Actual Jacobi cokernel and physical source compatibility

Original private PDELib R27 proofs by OpenAI Codex /resonant_cokernel_r27.
The source operator, potential compactness, weak PDE identification and closed
range are proved for the actual bounded planar Domain; none is supplied here
as a hypothesis. Mathlib's quotient topology, compact-identity criterion and
Hahn--Banach separation are reused through the two R27 generic modules.
The compatibility functionals act on the Poisson image of the physical source.
They are not identified with integrals against homogeneous PDE solutions:
that stronger self-adjoint/energy bridge still needs proof. Constants and
subspaces here concern a fixed potential, with no concentrating-uniform claim.
Private research use only.
-/
noncomputable section
open Set
namespace PDELibNextR27.JacobiCokernel
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR26.JacobiOperator
open PDELibNextR26.JacobiAlternative

/-- The true cokernel of the actual Jacobi operator is finite dimensional,
including resonant potentials. -/
theorem finiteDimensional_cokernel (D : Domain) (V : C(closure D.region,ℝ)) :
    FiniteDimensional ℝ
      (C(closure D.region,ℝ) ⧸ (jacobi D V).range) := by
  exact CompactCokernel.finiteDimensional_cokernel (potential D V)
    (potential_compact D V) (JacobiClosedRange.isClosed_range D V)

/-- Actual weak PDE solvability is bounded-functional compatibility with its
physical Poisson source, with no nonresonance hypothesis. -/
theorem exists_solution_iff (D : Domain) (V f : C(closure D.region,ℝ)) :
    (∃ u, IsJacobiSolution D V f u) ↔
      ∀ ℓ : C(closure D.region,ℝ) →L[ℝ] ℝ,
        (∀ u, ℓ (jacobi D V u) = 0) → ℓ (poisson D f) = 0 := by
  rw [← ClosedRangeCompatibility.mem_range_iff (jacobi D V)
    (JacobiClosedRange.isClosed_range D V)]
  simp only [isJacobiSolution_iff]
  rfl

/-- An incompatible physical source has a genuine bounded dual obstruction. -/
theorem no_solution_iff (D : Domain) (V f : C(closure D.region,ℝ)) :
    (¬∃ u, IsJacobiSolution D V f u) ↔
      ∃ ℓ : C(closure D.region,ℝ) →L[ℝ] ℝ,
        (∀ u, ℓ (jacobi D V u) = 0) ∧ ℓ (poisson D f) ≠ 0 := by
  rw [exists_solution_iff]
  push Not
  rfl

/-- Every bounded annihilator vanishes on the Poisson image of every actually
solvable physical source. -/
theorem compatibility_of_solution (D : Domain) (V f u : C(closure D.region,ℝ))
    (hu : IsJacobiSolution D V f u)
    (ℓ : C(closure D.region,ℝ) →L[ℝ] ℝ)
    (hℓ : ∀ v, ℓ (jacobi D V v) = 0) : ℓ (poisson D f) = 0 :=
  (exists_solution_iff D V f).mp ⟨u,hu⟩ ℓ hℓ

end PDELibNextR27.JacobiCokernel
