module

public import PDELib.Perturbation.RegularExpansion

/-! Successive nonlinear approximations for u = f + ε N(u). -/
public section
noncomputable section
open Function
open scoped NNReal
namespace PDELib.Perturbation.Expansion
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Each Picard substitution gains one power of the parameter. The estimate
holds simultaneously for all n and singles out the actual solution. -/
theorem nonlinear_picard (N : E → E) (f : E) {L : ℝ≥0} (hN : LipschitzWith L N)
    (ε : ℝ) (hsmall : ‖ε‖₊ * L < 1) :
    ∃ u : E, u = f + ε • N u ∧ (∀ v, v = f + ε • N v → v = u) ∧
      ∀ n : ℕ, dist ((fun x => f + ε • N x)^[n] f) u ≤
        (|ε| * (L : ℝ)) ^ n * (|ε| * ‖N f‖) / (1 - |ε| * (L : ℝ)) := by
  let T (x : E) := f + ε • N x
  have hl : LipschitzWith (‖ε‖₊ * L) T := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [T, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, NNReal.coe_mul,
      coe_nnNorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hN.dist_le_mul x y) (norm_nonneg ε)
  have hc : ContractingWith (‖ε‖₊ * L) T := ⟨hsmall,hl⟩
  refine ⟨hc.fixedPoint T,hc.fixedPoint_isFixedPt.symm,fun v hv => hc.fixedPoint_unique hv.symm,?_⟩
  intro n
  have h := hc.apriori_dist_iterate_fixedPoint_le f n
  have he : dist f (T f) = |ε| * ‖N f‖ := by simp [T, dist_eq_norm, norm_smul]
  simpa only [he, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, mul_comm (|ε| * ‖N f‖)] using h
end PDELib.Perturbation.Expansion
