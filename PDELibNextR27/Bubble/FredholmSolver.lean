import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Bounded normalized solver and finite-dimensional obstructions

Original PDELib R27 proofs by OpenAI Codex /root, private research use.
We directly reuse Mathlib's FredholmPackage (Jon Bannon, Anatole Dedecker,
Yongxi Lin, Patrick Massot, Oliver Nash, Filippo A. E. Nuccio) and the
topological complement API (Yury Kudryashov, Sharvil Kesarwani), under the
Apache-2.0 notices in the pinned dependency. The input here is a proved
Fredholm package. The physical Jacobi application discharges that input from
the actual compact Poisson operator; this generic module alone is not a PDE
existence theorem and makes no concentration-uniform assertion.
-/
noncomputable section
open Set Topology
namespace PDELibNextR27.FredholmSolver

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : E →L[ℝ] F}

/-- Closed range gives the strict-map hypothesis through the Banach open mapping theorem. -/
theorem strictMap_of_closedRange [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℝ] F) (hr : IsClosed (A.range : Set F)) : Topology.IsStrictMap A := by
  let : CompleteSpace A.range := hr.completeSpace_coe
  rw [Topology.isStrictMap_iff_isQuotientMap_rangeFactorization]
  exact A.rangeRestrict.isQuotientMap Set.rangeFactorization_surjective

variable (pkg : ContinuousLinearMap.FredholmPackage A)

/-- The bounded generalized inverse, normalized to the chosen kernel complement. -/
def inverse : F →L[ℝ] E := pkg.quasiInverse

/-- Projection onto the actual kernel, using the package's closed complement. -/
def kernelProjection : E →L[ℝ] E :=
  pkg.decDom.X₀.projectionL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm

/-- Projection onto a finite-dimensional complement of the actual range. -/
def obstruction : F →L[ℝ] F :=
  pkg.decCodom.X₀.projectionL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm

theorem inverse_mem (y : F) : inverse pkg y ∈ pkg.decDom.X₁ :=
  Subtype.coe_prop _

theorem kernelProjection_mem (x : E) : kernelProjection pkg x ∈ A.ker := by
  rw [pkg.ker_eq]
  exact Subtype.coe_prop _

theorem inverse_apply (y : F) :
    inverse pkg y = (pkg.equiv.symm (pkg.decCodom.proj y) : E) := rfl

theorem apply_inverse (y : F) : A (inverse pkg y) = y - obstruction pkg y := by
  calc
    A (inverse pkg y) = (pkg.decCodom.proj y : F) := by
      have h := DFunLike.congr_fun pkg.eq_equiv (inverse pkg y)
      simpa [inverse, ContinuousLinearMap.FredholmPackage.quasiInverse,
        FredholmDecomposition.proj] using h
    _ = y - obstruction pkg y :=
      Submodule.projectionL_eq_self_sub_projectionL pkg.decCodom.isTopCompl.symm y

theorem inverse_apply_operator (x : E) :
    inverse pkg (A x) = x - kernelProjection pkg x := by
  calc
    inverse pkg (A x) = (pkg.decDom.proj x : E) := by
      have h := DFunLike.congr_fun pkg.eq_equiv x
      rw [h]
      simp [inverse, ContinuousLinearMap.FredholmPackage.quasiInverse,
        FredholmDecomposition.proj]
    _ = x - kernelProjection pkg x :=
      Submodule.projectionL_eq_self_sub_projectionL pkg.decDom.isTopCompl.symm x

theorem obstruction_eq_zero_iff (y : F) :
    obstruction pkg y = 0 ↔ y ∈ A.range := by
  rw [pkg.range_eq]
  change ((pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁
    pkg.decCodom.isTopCompl.symm y : pkg.decCodom.X₀) : F) = 0 ↔ _
  simpa only [Submodule.coe_eq_zero] using
    (Submodule.projectionOntoL_apply_eq_zero_iff pkg.decCodom.isTopCompl.symm (x := y))

theorem kernelProjection_eq_zero_iff (x : E) :
    kernelProjection pkg x = 0 ↔ x ∈ pkg.decDom.X₁ := by
  change ((pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁
    pkg.decDom.isTopCompl.symm x : pkg.decDom.X₀) : E) = 0 ↔ _
  simpa only [Submodule.coe_eq_zero] using
    (Submodule.projectionOntoL_apply_eq_zero_iff pkg.decDom.isTopCompl.symm (x := x))

theorem solves_iff (y : F) :
    A (inverse pkg y) = y ↔ obstruction pkg y = 0 := by
  rw [apply_inverse, sub_eq_self]

theorem solvable_iff (y : F) :
    (∃ x, A x = y) ↔ obstruction pkg y = 0 := by
  rw [obstruction_eq_zero_iff]
  rfl

theorem all_solutions (y : F) (hy : obstruction pkg y = 0) (x : E) :
    A x = y ↔ ∃ k : A.ker, x = inverse pkg y + k := by
  constructor
  · intro hx
    refine ⟨⟨x - inverse pkg y, ?_⟩, by simp⟩
    change A (x - inverse pkg y) = 0
    rw [map_sub, hx, (solves_iff pkg y).mpr hy, sub_self]
  · rintro ⟨k, rfl⟩
    rw [map_add, (solves_iff pkg y).mpr hy]
    have hk : A k = 0 := k.property
    rw [hk, add_zero]

theorem normalized_unique (y : F) (hy : obstruction pkg y = 0) :
    ∃! x, A x = y ∧ kernelProjection pkg x = 0 := by
  refine ⟨inverse pkg y, ⟨(solves_iff pkg y).mpr hy,
    (kernelProjection_eq_zero_iff pkg _).mpr (inverse_mem pkg y)⟩, ?_⟩
  intro x hx
  have h := inverse_apply_operator pkg x
  rw [hx.1, hx.2, sub_zero] at h
  exact h.symm

theorem inverse_norm_le (y : F) :
    ‖inverse pkg y‖ ≤ ‖inverse pkg‖ * ‖y‖ := (inverse pkg).le_opNorm y

end PDELibNextR27.FredholmSolver
