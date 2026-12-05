module

public import PDELib.Operators.FiniteModeBounds
public import Mathlib.Analysis.InnerProductSpace.Subspace

/-! # Counting orthonormal eigenmodes above a threshold 
估计紧算子上超过指定阈值的正交特征模态数量。
-/

@[expose] public section

namespace PDELib.Operators.FiniteModeBounds

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A lower bound on the moduli of eigenvalues gives a lower bound on their whole
orthonormal span. The eigenvalues may coincide or have different arguments. -/
theorem lower_bound_on_eigenmode_span {ι : Type*} [Fintype ι] (A : H →L[𝕜] H)
    (v : ι → H) (μ : ι → 𝕜) (hv : Orthonormal 𝕜 v)
    (heigen : ∀ i, A (v i) = μ i • v i) {c : ℝ} (hc : 0 ≤ c)
    (hμ : ∀ i, c ≤ ‖μ i‖) {x : H} (hx : x ∈ Submodule.span 𝕜 (Set.range v)) :
    c * ‖x‖ ≤ ‖A x‖ := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hx
  have hsum (b : ι → 𝕜) : ‖∑ i, b i • v i‖ ^ 2 = ∑ i, ‖b i‖ ^ 2 :=
    hv.orthogonalFamily.norm_sum b Finset.univ
  simp only [map_sum, map_smul, heigen, smul_smul]
  apply (sq_le_sq₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, hsum, hsum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hc (norm_nonneg _)).mpr (hμ i)) (sq_nonneg _)

/-- A single count bounds every orthonormal family of eigenmodes above the threshold
throughout a norm ball around a compact operator. No self-adjointness is needed if an
orthonormal family is supplied. -/
theorem uniform_eigenmode_count (K : H →L[𝕜] H) (hK : IsCompactOperator K)
    {δ c : ℝ} (hδ : 0 ≤ δ) (hgap : δ < c) :
    ∃ N : ℕ, ∀ (A : H →L[𝕜] H), ‖A - K‖ ≤ δ →
      ∀ (n : ℕ) (v : Fin n → H) (μ : Fin n → 𝕜),
        Orthonormal 𝕜 v → (∀ i, A (v i) = μ i • v i) → (∀ i, c ≤ ‖μ i‖) → n ≤ N := by
  obtain ⟨N, hN⟩ := uniform_dimension_near_compact K hK hgap
  refine ⟨N, fun A hA n v μ hv heigen hμ => ?_⟩
  have bound := (hN A hA (Submodule.span 𝕜 (Set.range v)) fun _ hx =>
    lower_bound_on_eigenmode_span A v μ hv heigen (hδ.trans hgap.le) hμ hx).2
  simpa only [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin] using bound

end PDELib.Operators.FiniteModeBounds
