import PDELibNextR27.Bubble.CompactClosedRange
import PDELibNextR27.Bubble.CompactCokernel
import PDELibNextR27.Bubble.CompactFredholm
import PDELibNextR26.Bubble.JacobiAlternative

/-!
# Actual two-component Dirichlet Jacobi equations with fixed matrix potential

Original private PDELib R27 proofs by OpenAI Codex /coupled_r27.
The four coefficients are actual continuous functions on the original closure.
The physical definition is two original weak Poisson equations with genuine
zero boundary data; the compact operator representation is proved afterwards.
We reuse Mathlib product continuous linear maps and compact-operator calculus
(Bhavik Mehta and the Mathlib contributors), and the inherited actual Poisson
construction with its DifferentialGeometry sources and author notices.

There is no smallness, symmetry, diagonal or nonresonance assumption. This is
fixed-potential Banach Fredholm theory. It does not establish an energy-space
symmetrization, a concentrating scale-uniform inverse, nonlinear sublinear
estimates, or a two-component concentrating branch. Personal research use only.
-/
noncomputable section
open Set
namespace PDELibNextR27.CoupledJacobi
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR25.DomainContinuousExtension

abbrev Field (D : Domain) := C(closure D.region,ℝ)
abbrev State (D : Domain) := Field D × Field D

/-- One physical row of the continuous matrix potential. -/
def row (D : Domain) (a b : Field D) : State D →L[ℝ] Field D :=
  (ContinuousLinearMap.mul ℝ (Field D) a).comp (ContinuousLinearMap.fst ℝ _ _) +
  (ContinuousLinearMap.mul ℝ (Field D) b).comp (ContinuousLinearMap.snd ℝ _ _)

@[simp] theorem row_apply (D : Domain) (a b : Field D) (u : State D) :
    row D a b u = a*u.1+b*u.2 := rfl

/-- Compact potential term built from the actual Dirichlet Poisson solver. -/
def potential (D : Domain) (a b c d : Field D) : State D →L[ℝ] State D :=
  ((poisson D).comp (row D a b)).prod ((poisson D).comp (row D c d))

def jacobi (D : Domain) (a b c d : Field D) : State D →L[ℝ] State D :=
  1-potential D a b c d

def source (D : Domain) : State D →L[ℝ] State D :=
  (poisson D).prodMap (poisson D)

@[simp] theorem potential_apply (D : Domain) (a b c d : Field D) (u : State D) :
    potential D a b c d u = (poisson D (a*u.1+b*u.2),poisson D (c*u.1+d*u.2)) := rfl

@[simp] theorem source_apply (D : Domain) (f : State D) :
    source D f = (poisson D f.1,poisson D f.2) := rfl

/-- The two original weak Dirichlet equations, not defined as an operator equation. -/
def IsSolution (D : Domain) (a b c d : Field D) (f u : State D) : Prop :=
  PDELibNextR25.DomainPoissonWellPosed.IsSolution D
    (f.1+(a*u.1+b*u.2)) (extend D u.1) ∧
  PDELibNextR25.DomainPoissonWellPosed.IsSolution D
    (f.2+(c*u.1+d*u.2)) (extend D u.2)

theorem weakPoisson_iff (D : Domain) (g u : Field D) :
    PDELibNextR25.DomainPoissonWellPosed.IsSolution D g (extend D u) ↔
      u=poisson D g := by
  simpa [PDELibNextR26.JacobiOperator.IsJacobiSolution,
    PDELibNextR26.JacobiOperator.jacobi,PDELibNextR26.JacobiOperator.potential]
    using (PDELibNextR26.JacobiOperator.isJacobiSolution_iff D 0 g u)

/-- Exact equivalence with the original coupled weak PDE on the original domain. -/
theorem isSolution_iff (D : Domain) (a b c d : Field D) (f u : State D) :
    IsSolution D a b c d f u ↔ jacobi D a b c d u=source D f := by
  simp only [IsSolution,weakPoisson_iff]
  rw [(poisson D).map_add f.1 _,(poisson D).map_add f.2 _]
  change (_ ∧ _) ↔ (u.1-poisson D (a*u.1+b*u.2),
    u.2-poisson D (c*u.1+d*u.2))=(poisson D f.1,poisson D f.2)
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨sub_eq_iff_eq_add.mpr h₁,sub_eq_iff_eq_add.mpr h₂⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨sub_eq_iff_eq_add.mp h₁,sub_eq_iff_eq_add.mp h₂⟩

theorem potential_compact (D : Domain) (a b c d : Field D) :
    IsCompactOperator (potential D a b c d) := by
  have h₁ := ((PDELibNextR26.DomainPoissonCompact.poisson_compact D).comp_clm
    (row D a b)).clm_comp (ContinuousLinearMap.inl ℝ (Field D) (Field D))
  have h₂ := ((PDELibNextR26.DomainPoissonCompact.poisson_compact D).comp_clm
    (row D c d)).clm_comp (ContinuousLinearMap.inr ℝ (Field D) (Field D))
  convert h₁.add h₂ using 1
  ext u <;> simp [potential]

theorem isClosed_range (D : Domain) (a b c d : Field D) :
    IsClosed ((jacobi D a b c d).range : Set (State D)) :=
  CompactClosedRange.isClosed_range (potential D a b c d) (potential_compact D a b c d)

theorem finiteDimensional_kernel (D : Domain) (a b c d : Field D) :
    FiniteDimensional ℝ (jacobi D a b c d).ker :=
  CompactClosedRange.finiteDimensional_kernel (potential D a b c d)
    (potential_compact D a b c d)

theorem finiteDimensional_cokernel (D : Domain) (a b c d : Field D) :
    FiniteDimensional ℝ (State D ⧸ (jacobi D a b c d).range) :=
  CompactCokernel.finiteDimensional_cokernel (potential D a b c d)
    (potential_compact D a b c d) (isClosed_range D a b c d)

theorem mem_kernel_iff (D : Domain) (a b c d : Field D) (u : State D) :
    u∈(jacobi D a b c d).ker ↔ IsSolution D a b c d 0 u := by
  rw [isSolution_iff,map_zero]
  rfl

theorem solution_zero_boundary (D : Domain) (a b c d : Field D) (f u : State D)
    (hu : IsSolution D a b c d f u) (x : frontier D.region) :
    u.1 ⟨x,frontier_subset_closure x.property⟩=0 ∧
      u.2 ⟨x,frontier_subset_closure x.property⟩=0 := by
  rw [← extend_apply D u.1 ⟨x,frontier_subset_closure x.property⟩,
    ← extend_apply D u.2 ⟨x,frontier_subset_closure x.property⟩]
  exact ⟨hu.1.2.1 x x.property,hu.2.2.1 x x.property⟩

/-- Fredholmness of the actual matrix-potential problem, including resonance. -/
theorem isFredholm (D : Domain) (a b c d : Field D) :
    (jacobi D a b c d).IsFredholm :=
  CompactFredholm.isFredholm (potential D a b c d) (potential_compact D a b c d)

/-- Chosen closed Banach complements, proved to exist without a spectral assumption. -/
def decomposition (D : Domain) (a b c d : Field D) :
    ContinuousLinearMap.FredholmPackage (jacobi D a b c d) :=
  Classical.choice (isFredholm D a b c d).nonempty_fredholmPackage

def inverse (D : Domain) (a b c d : Field D) : State D →L[ℝ] State D :=
  FredholmSolver.inverse (decomposition D a b c d)

def kernelProjection (D : Domain) (a b c d : Field D) : State D →L[ℝ] State D :=
  FredholmSolver.kernelProjection (decomposition D a b c d)

def obstruction (D : Domain) (a b c d : Field D) : State D →L[ℝ] State D :=
  FredholmSolver.obstruction (decomposition D a b c d)

def solutionOperator (D : Domain) (a b c d : Field D) : State D →L[ℝ] State D :=
  (inverse D a b c d).comp (source D)

theorem apply_inverse (D : Domain) (a b c d : Field D) (g : State D) :
    jacobi D a b c d (inverse D a b c d g) = g-obstruction D a b c d g :=
  FredholmSolver.apply_inverse (decomposition D a b c d) g

theorem inverse_apply (D : Domain) (a b c d : Field D) (u : State D) :
    inverse D a b c d (jacobi D a b c d u) = u-kernelProjection D a b c d u :=
  FredholmSolver.inverse_apply_operator (decomposition D a b c d) u

theorem exists_solution_iff (D : Domain) (a b c d : Field D) (f : State D) :
    (∃u,IsSolution D a b c d f u) ↔ obstruction D a b c d (source D f)=0 := by
  simp only [isSolution_iff]
  exact FredholmSolver.solvable_iff (decomposition D a b c d) (source D f)

/-- The bounded response solves the original physical equations precisely for compatible data. -/
theorem solutionOperator_isSolution_iff (D : Domain) (a b c d : Field D) (f : State D) :
    IsSolution D a b c d f (solutionOperator D a b c d f) ↔
      obstruction D a b c d (source D f)=0 := by
  rw [isSolution_iff]
  exact FredholmSolver.solves_iff (decomposition D a b c d) (source D f)

theorem all_solutions (D : Domain) (a b c d : Field D) (f u : State D)
    (hf : obstruction D a b c d (source D f)=0) :
    IsSolution D a b c d f u ↔
      ∃k : (jacobi D a b c d).ker,u=solutionOperator D a b c d f+k := by
  rw [isSolution_iff]
  exact FredholmSolver.all_solutions (decomposition D a b c d) (source D f) hf u

theorem normalized_unique (D : Domain) (a b c d : Field D) (f : State D)
    (hf : obstruction D a b c d (source D f)=0) :
    ∃!u,IsSolution D a b c d f u ∧ kernelProjection D a b c d u=0 := by
  simp only [isSolution_iff]
  exact FredholmSolver.normalized_unique (decomposition D a b c d) (source D f) hf

/-- Fixed-potential norm bound for the uniquely normalized actual coupled solution. -/
theorem normalized_bound (D : Domain) (a b c d : Field D) (f u : State D)
    (hu : IsSolution D a b c d f u) (hn : kernelProjection D a b c d u=0) :
    ‖u‖≤‖solutionOperator D a b c d‖*‖f‖ := by
  have he := inverse_apply D a b c d u
  rw [(isSolution_iff D a b c d f u).mp hu,hn,sub_zero] at he
  have h : u=solutionOperator D a b c d f := he.symm
  rw [h]
  exact (solutionOperator D a b c d).le_opNorm f

end PDELibNextR27.CoupledJacobi
