module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import PDELib.Variational.QuarticExtremal

/-! # Discrete spectrum of a compact Hilbert embedding
A compact injective value map induces the real weak eigenproblem
⟪u,v⟫ = lam ⟪ju,jv⟫. Its modes span a dense subspace and have finite multiplicity.
紧嵌入的伴随与嵌入之积给出弱特征值问题，以下定理验证其完备性及重数。 -/

@[expose] public noncomputable section
open ContinuousLinearMap Submodule LinearMap Module Module.End Set
open scoped InnerProductSpace
namespace PDELib.Operators.CompactEnergySpectrum
variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

/-- The compact inverse in energy variables. -/
def gram (j : H →L[ℝ] L) : H →L[ℝ] H := j.adjoint.comp j

/-- The weak eigen-equation at eigenvalue lam. -/
def Mode (j : H →L[ℝ] L) (lam : ℝ) (u : H) := ∀ v, inner ℝ u v = lam * inner ℝ (j u) (j v)

theorem gram_pair (j : H →L[ℝ] L) (u v : H) :
    inner ℝ (gram j u) v = inner ℝ (j u) (j v) := j.adjoint_inner_left _ _

theorem gram_symmetric (j : H →L[ℝ] L) : (gram j).IsSymmetric := by
  intro x y
  exact (gram_pair j x y).trans (j.adjoint_inner_right _ _).symm

theorem mode_of_eigenspace (j : H →L[ℝ] L) {t : ℝ} (ht : t ≠ 0) {v : H}
    (hv : v ∈ eigenspace (gram j).toLinearMap t) : Mode j t⁻¹ v := by
  have h := mem_eigenspace_iff.mp hv
  intro w
  have e := gram_pair j v w
  change gram j v = t • v at h
  rw [h,real_inner_smul_left] at e
  rw [← e, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]

theorem eigenvalue_positive (j : H →L[ℝ] L) (hi : Function.Injective j)
    {t : ℝ} {v : H} (hv : v ∈ eigenspace (gram j).toLinearMap t) (hne : v ≠ 0) :
    0 < t := by
  have h := mem_eigenspace_iff.mp hv
  change gram j v = t • v at h
  have e := gram_pair j v v
  rw [h,real_inner_smul_left] at e
  have hjv : j v ≠ 0 := fun hz => hne (hi (hz.trans (map_zero j).symm))
  exact (mul_pos_iff_of_pos_right (real_inner_self_pos.mpr hne)).mp
    (e ▸ real_inner_self_pos.mpr hjv)

/-- Every nonzero mode is a weak eigenfunction at a positive eigenvalue. The zero
eigenspace of the compact inverse is trivial if the embedding is injective. -/
theorem spectral_resolution (j : H →L[ℝ] L) (hj : IsCompactOperator j) (hi : Function.Injective j) :
    (⨆ t : ℝ, eigenspace (gram j).toLinearMap t).topologicalClosure = ⊤ ∧
    (∀ t : ℝ, FiniteDimensional ℝ (eigenspace (gram j).toLinearMap t)) ∧
    ∀ (t : ℝ) (v : H), v ∈ eigenspace (gram j).toLinearMap t → v ≠ 0 →
      0 < t ∧ Mode j t⁻¹ v := by
  have hc : IsCompactOperator (gram j) := hj.clm_comp j.adjoint
  have hs := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc (gram_symmetric j)
  constructor
  · rw [← Submodule.orthogonal_orthogonal_eq_closure, hs, Submodule.bot_orthogonal_eq_top]
  constructor
  · intro t
    by_cases ht : t = 0
    · subst t
      have hz : eigenspace (gram j).toLinearMap 0 = ⊥ := by
        apply eq_bot_iff.mpr
        intro v hv
        by_contra h
        exact (lt_irrefl 0) (eigenvalue_positive j hi hv (by simpa using h))
      rw [hz]
      infer_instance
    · exact ContinuousLinearMap.finite_dimensional_eigenspace hc t ht
  · intro t v hv hv0
    have ht := eigenvalue_positive j hi hv hv0
    exact ⟨ht,mode_of_eigenspace j ht.ne' hv⟩

end PDELib.Operators.CompactEnergySpectrum
