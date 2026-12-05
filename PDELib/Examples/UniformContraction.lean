module

public import PDELib.Perturbation.UniformContraction
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Parameter continuity for every affine contraction factor `0 ≤ K < 1`.
The supplied fixed point is verified algebraically before the continuity API is used. -/

public section
open scoped NNReal

namespace PDELib.Examples

theorem affine_fixed_points_continuous (K : ℝ≥0) (hK : K < 1) :
    Continuous (fun p : ℝ => p / (1 - (K : ℝ))) := by
  have hpos : 0 < 1 - (K : ℝ) := sub_pos.mpr hK
  apply Perturbation.UniformContraction.fixedPoints_continuous
    (T := fun p x : ℝ => (K : ℝ) * x + p) (K := K)
  · intro p
    refine ⟨hK, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    have hsub : (K : ℝ) * x + p - ((K : ℝ) * y + p) = (K : ℝ) * (x - y) := by ring
    simp only [Real.dist_eq, hsub, abs_mul, abs_of_nonneg K.coe_nonneg]
    exact le_rfl
  · intro p
    change (K : ℝ) * (p / (1 - (K : ℝ))) + p = p / (1 - (K : ℝ))
    field_simp [hpos.ne']
    ring
  · intro p
    exact (continuous_const.add continuous_id).continuousAt

end PDELib.Examples
