import PDELibNextR26.Bubble.JacobiOperator
import PDELibNextR26.Bubble.DomainPoissonCompact
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Compact Jacobi alternative for the actual original-domain weak PDE

Original private PDELib R26 proofs by OpenAI Codex /jacobi_rebuild_r26.
The actual Poisson compactness is proved from the physical logarithmic potential
and Perron boundary correction in DomainPoissonCompact, and is not an input.
We reuse Mathlib's compact-operator Fredholm alternative by Bhavik Mehta and
finite-dimensional compact-identity criterion by Anatole Dedecker, Bhavik Mehta
and Thomas Browning. Their Apache-2.0 notices remain in the pinned dependency.
Nonresonance here means that the actual homogeneous weak PDE has no nonzero
continuous zero-trace solution. It is not a claimed theorem for every potential.
The constructed inverse is for a fixed domain and a fixed continuous potential;
no scale-uniform concentrating complement estimate or general closed-range /
finite-cokernel theorem is asserted by this file. Private research use only.
-/
noncomputable section
open Set
namespace PDELibNextR26.JacobiAlternative
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open JacobiOperator

/-- Compactness of the actual Jacobi potential term, with no smallness condition. -/
theorem potential_compact (D : Domain) (V : C(closure D.region,ℝ)) :
    IsCompactOperator (potential D V) :=
  (DomainPoissonCompact.poisson_compact D).comp_clm
    (ContinuousLinearMap.mul ℝ C(closure D.region,ℝ) V)

/-- The genuine homogeneous weak-Dirichlet kernel is finite dimensional.
The argument restricts the actual compact potential operator to its fixed points. -/
theorem finiteDimensional_kernel (D : Domain) (V : C(closure D.region,ℝ)) :
    FiniteDimensional ℝ (jacobi D V).ker := by
  let K := (jacobi D V).ker
  have hfix (u : K) : potential D V u=u := by
    have H : jacobi D V u=0 := u.property
    exact (sub_eq_zero.mp H).symm
  have hmap (u : K) : potential D V u∈K := by
    rw [hfix u]
    exact u.property
  have hc := ((potential_compact D V).comp_clm K.subtypeL).codRestrict hmap
    (jacobi D V).isClosed_ker
  have he : Set.codRestrict ((potential D V) ∘ K.subtypeL) K hmap=(id : K → K) := by
    funext u
    exact Subtype.ext (hfix u)
  rw [he] at hc
  exact FiniteDimensional.of_isCompactOperator_id hc

/-- Nonresonance is stated using the actual homogeneous weak PDE. -/
def Nonresonant (D : Domain) (V : C(closure D.region,ℝ)) : Prop :=
  ∀u : C(closure D.region,ℝ), IsJacobiSolution D V 0 u → u=0

/-- The physical weak-kernel condition yields an actual invertible bounded operator. -/
theorem isUnit_jacobi (D : Domain) (V : C(closure D.region,ℝ))
    (hn : Nonresonant D V) : IsUnit (jacobi D V) := by
  have he : ¬Module.End.HasEigenvalue
      (potential D V : Module.End ℝ C(closure D.region,ℝ)) 1 := by
    intro h
    obtain ⟨u,hu⟩ := h.exists_hasEigenvector
    have hf : potential D V u=u := by simpa using hu.apply_eq_smul
    have hk : u∈(jacobi D V).ker := by
      change u-potential D V u=0
      rw [hf,sub_self]
    exact hu.2 (hn u ((mem_kernel_iff D V u).mp hk))
  have hr := ((potential_compact D V).hasEigenvalue_or_mem_resolventSet
    (one_ne_zero : (1 : ℝ)≠0)).resolve_left he
  rw [spectrum.mem_resolventSet_iff] at hr
  simpa [jacobi] using hr

/-- The actual operator equivalence obtained from the fixed-potential alternative. -/
def equivalence (D : Domain) (V : C(closure D.region,ℝ))
    (hn : Nonresonant D V) : C(closure D.region,ℝ) ≃L[ℝ] C(closure D.region,ℝ) :=
  ContinuousLinearEquiv.ofUnit (isUnit_jacobi D V hn).unit

@[simp] theorem equivalence_apply (D : Domain) (V u : C(closure D.region,ℝ))
    (hn : Nonresonant D V) : equivalence D V hn u=jacobi D V u := by
  change (isUnit_jacobi D V hn).unit.val u=jacobi D V u
  rw [IsUnit.unit_spec]

/-- A bounded linear solution operator for every genuine continuous physical source. -/
def solutionOperator (D : Domain) (V : C(closure D.region,ℝ))
    (hn : Nonresonant D V) : C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  (equivalence D V hn).symm.toContinuousLinearMap.comp (poisson D)

theorem solutionOperator_isSolution (D : Domain) (V f : C(closure D.region,ℝ))
    (hn : Nonresonant D V) : IsJacobiSolution D V f (solutionOperator D V hn f) := by
  rw [isJacobiSolution_iff,← equivalence_apply D V _ hn]
  exact (equivalence D V hn).apply_symm_apply (poisson D f)

theorem identify (D : Domain) (V f u : C(closure D.region,ℝ))
    (hn : Nonresonant D V) (hu : IsJacobiSolution D V f u) :
    u=solutionOperator D V hn f := by
  apply (equivalence D V hn).injective
  rw [equivalence_apply,equivalence_apply]
  exact ((isJacobiSolution_iff D V f u).mp hu).trans
    ((isJacobiSolution_iff D V f _).mp (solutionOperator_isSolution D V f hn)).symm

theorem existsUnique_solution (D : Domain) (V f : C(closure D.region,ℝ))
    (hn : Nonresonant D V) : ∃!u, IsJacobiSolution D V f u :=
  ⟨solutionOperator D V hn f,solutionOperator_isSolution D V f hn,
    fun u hu => identify D V f u hn hu⟩

/-- A true fixed-potential bound. The constant can depend on D and V. -/
theorem exists_bound (D : Domain) (V : C(closure D.region,ℝ))
    (hn : Nonresonant D V) :
    ∃C : ℝ, 0≤C ∧ ∀f u, IsJacobiSolution D V f u → ‖u‖≤C*‖f‖ := by
  refine ⟨‖solutionOperator D V hn‖,norm_nonneg (solutionOperator D V hn),?_⟩
  intro f u hu
  rw [identify D V f u hn hu]
  exact (solutionOperator D V hn).le_opNorm f

/-- The physical alternative: a nonzero homogeneous weak solution, or a
bounded linear solver for every original closure source. -/
theorem alternative (D : Domain) (V : C(closure D.region,ℝ)) :
    (∃u : C(closure D.region,ℝ),u≠0 ∧ IsJacobiSolution D V 0 u) ∨
      ∃S : C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ),
        ∀f, IsJacobiSolution D V f (S f) ∧ ∀u, IsJacobiSolution D V f u → u=S f := by
  by_cases hn : Nonresonant D V
  · exact Or.inr ⟨solutionOperator D V hn,fun f =>
      ⟨solutionOperator_isSolution D V f hn,fun u hu => identify D V f u hn hu⟩⟩
  · simp only [Nonresonant,not_forall] at hn
    obtain ⟨u,hu⟩ := hn
    push Not at hu
    exact Or.inl ⟨u,hu.2,hu.1⟩

end PDELibNextR26.JacobiAlternative
