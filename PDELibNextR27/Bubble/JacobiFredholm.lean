import PDELibNextR27.Bubble.JacobiCokernel
import PDELibNextR27.Bubble.CompactFredholm

/-!
# Actual fixed-potential Jacobi complements and physical normalized solver

Original PDELib R27 proofs by OpenAI Codex /root, private research use.
The closed range, finite kernel and finite cokernel are proved from the actual
Dirichlet Poisson operator, even at resonance. We reuse Mathlib's proved
Fredholm decomposition construction; authors are acknowledged in FredholmSolver.
Neither an inverse nor a complementary projection is assumed.

These are chosen Banach complements in C(closure D), for fixed D and V.
They are not asserted to be H₀¹-orthogonal, bubble-moment complements, or
continuous in V; their bounds are not uniform along a concentrating family.
The finite-dimensional obstruction acts on the physical Poisson source.
All physical solution statements use the original weak PDE definition.
-/
noncomputable section
open Set
namespace PDELibNextR27.JacobiFredholm
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR26.JacobiOperator

/-- The actual Jacobi operator is Fredholm for every continuous fixed potential. -/
theorem isFredholm (D : Domain) (V : C(closure D.region,ℝ)) :
    (jacobi D V).IsFredholm :=
  CompactFredholm.isFredholm (potential D V)
    (PDELibNextR26.JacobiAlternative.potential_compact D V)

/-- A proved, chosen topological decomposition of the physical Jacobi operator. -/
def decomposition (D : Domain) (V : C(closure D.region,ℝ)) :
    ContinuousLinearMap.FredholmPackage (jacobi D V) :=
  Classical.choice (isFredholm D V).nonempty_fredholmPackage

def kernelProjection (D : Domain) (V : C(closure D.region,ℝ)) :
    C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  FredholmSolver.kernelProjection (decomposition D V)

def obstruction (D : Domain) (V : C(closure D.region,ℝ)) :
    C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  FredholmSolver.obstruction (decomposition D V)

/-- Full bounded generalized inverse, with its finite-dimensional defect explicit. -/
def inverse (D : Domain) (V : C(closure D.region,ℝ)) :
    C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  FredholmSolver.inverse (decomposition D V)

/-- Bounded response to a physical source; it solves the PDE exactly when compatible. -/
def solutionOperator (D : Domain) (V : C(closure D.region,ℝ)) :
    C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  (inverse D V).comp (poisson D)

theorem apply_inverse (D : Domain) (V g : C(closure D.region,ℝ)) :
    jacobi D V (inverse D V g) = g - obstruction D V g :=
  FredholmSolver.apply_inverse (decomposition D V) g

theorem inverse_apply (D : Domain) (V u : C(closure D.region,ℝ)) :
    inverse D V (jacobi D V u) = u - kernelProjection D V u :=
  FredholmSolver.inverse_apply_operator (decomposition D V) u

theorem kernelProjection_isSolution (D : Domain) (V u : C(closure D.region,ℝ)) :
    IsJacobiSolution D V 0 (kernelProjection D V u) :=
  (mem_kernel_iff D V _).mp
    (FredholmSolver.kernelProjection_mem (decomposition D V) u)

theorem solutionOperator_isSolution_iff (D : Domain)
    (V f : C(closure D.region,ℝ)) :
    IsJacobiSolution D V f (solutionOperator D V f) ↔
      obstruction D V (poisson D f) = 0 := by
  rw [isJacobiSolution_iff]
  exact FredholmSolver.solves_iff (decomposition D V) (poisson D f)

theorem exists_solution_iff (D : Domain) (V f : C(closure D.region,ℝ)) :
    (∃ u, IsJacobiSolution D V f u) ↔ obstruction D V (poisson D f) = 0 := by
  simp only [isJacobiSolution_iff]
  exact FredholmSolver.solvable_iff (decomposition D V) (poisson D f)

theorem all_solutions (D : Domain) (V f u : C(closure D.region,ℝ))
    (hf : obstruction D V (poisson D f) = 0) :
    IsJacobiSolution D V f u ↔
      ∃ k : (jacobi D V).ker, u = solutionOperator D V f + k := by
  rw [isJacobiSolution_iff]
  exact FredholmSolver.all_solutions (decomposition D V) (poisson D f) hf u

/-- Unique solution after imposing the proved, chosen kernel-complement normalization. -/
theorem normalized_unique (D : Domain) (V f : C(closure D.region,ℝ))
    (hf : obstruction D V (poisson D f) = 0) :
    ∃! u, IsJacobiSolution D V f u ∧ kernelProjection D V u = 0 := by
  simp only [isJacobiSolution_iff]
  exact FredholmSolver.normalized_unique (decomposition D V) (poisson D f) hf

/-- A genuine a priori bound for the normalized physical solution, at resonance too. -/
theorem normalized_bound (D : Domain) (V f u : C(closure D.region,ℝ))
    (hu : IsJacobiSolution D V f u) (hn : kernelProjection D V u = 0) :
    ‖u‖ ≤ ‖solutionOperator D V‖ * ‖f‖ := by
  have he := inverse_apply D V u
  rw [(isJacobiSolution_iff D V f u).mp hu, hn, sub_zero] at he
  have h : u = solutionOperator D V f := he.symm
  rw [h]
  exact (solutionOperator D V).le_opNorm f

/-- The compatible normalized solution has the actual original boundary value zero. -/
theorem solution_zero_boundary (D : Domain) (V f : C(closure D.region,ℝ))
    (hf : obstruction D V (poisson D f) = 0) :
    solutionOperator D V f ∈ zeroTrace D := by
  change PDELibNextR24.HarmonicSpatialDerivative.boundaryTrace D _ = 0
  ext x
  exact PDELibNextR26.JacobiOperator.solution_zero_boundary D V f _
    ((solutionOperator_isSolution_iff D V f).mpr hf) x

/-- The actual closed complement selected by the proved Fredholm construction. -/
def kernelComplement (D : Domain) (V : C(closure D.region,ℝ)) :
    Submodule ℝ C(closure D.region,ℝ) := (decomposition D V).decDom.X₁

theorem isTopCompl_kernel (D : Domain) (V : C(closure D.region,ℝ)) :
    Submodule.IsTopCompl (kernelComplement D V) (jacobi D V).ker := by
  rw [(decomposition D V).ker_eq]
  exact (decomposition D V).decDom.isTopCompl

/-- The fixed-potential inverse controls the distance representative modulo the full kernel. -/
theorem bound_modulo_kernel (D : Domain) (V u : C(closure D.region,ℝ)) :
    ‖u - kernelProjection D V u‖ ≤ ‖inverse D V‖ * ‖jacobi D V u‖ := by
  rw [← inverse_apply]
  exact (inverse D V).le_opNorm _

/-- The chosen obstruction space is finite dimensional by a proved cokernel theorem. -/
theorem finiteDimensional_obstructionSpace (D : Domain) (V : C(closure D.region,ℝ)) :
    FiniteDimensional ℝ (decomposition D V).decCodom.X₀ :=
  (decomposition D V).decCodom.finite_X₀

theorem obstruction_mem (D : Domain) (V g : C(closure D.region,ℝ)) :
    obstruction D V g ∈ (decomposition D V).decCodom.X₀ := Subtype.coe_prop _

end PDELibNextR27.JacobiFredholm
