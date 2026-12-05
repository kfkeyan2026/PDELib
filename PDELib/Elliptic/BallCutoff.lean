module

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.TestSupport
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Uniform cutoffs on dyadic coordinate balls

A single compactly supported smooth profile gives a family of cutoffs with
cell-gradient bound `C / r`. The balls below use the native supremum norm
on the coordinate space. The gradient uses the Euclidean norm on vectors.

构造欧氏坐标球的光滑截断并控制其梯度。
-/

@[expose] public section

noncomputable section

open Set Metric Function
open scoped ContDiff
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak

namespace PDELib.Elliptic

/-- A cutoff equal to one on the closed ball of radius `r` and supported
strictly inside the ball of radius `2r`. One constant serves all centers and
radii in the same dimension. -/
theorem exists_dyadic_ball_cutoffs (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CellCoordinates m) (r : ℝ), 0 < r →
      ∃ η : CellCoordinates m → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        tsupport η ⊆ ball a (2 * r) ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ closedBall a r, η x = 1) ∧ (∀ x, ‖cellGradient η x‖ ≤ C / r) := by
  obtain ⟨φ, hφ, hval, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) (isOpen_ball (x := (0 : CellCoordinates m)) (ε := (3 / 2 : ℝ)))
    (isClosed_closedBall (x := 0) (ε := 1)) (closedBall_subset_ball (by norm_num))
  have hs : HasCompactSupport φ := by
    rw [HasCompactSupport, tsupport, hsupp, closure_ball _ (by norm_num)]
    exact isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := ((hasCompactSupport_cellGradient hs).isCompact_range
    (continuous_cellGradient (hφ.of_le (by simp)))).isBounded.exists_norm_le
  have hnorm : ∀ x, ‖cellGradient φ x‖ ≤ C := fun x ↦ hC _ (mem_range_self x)
  refine ⟨C, (norm_nonneg _).trans (hnorm 0), ?_⟩
  intro a r hr
  let F : CellCoordinates m → CellCoordinates m := fun x ↦ r⁻¹ • (x - a)
  have hF : ContDiff ℝ ∞ F := (contDiff_id.sub contDiff_const).const_smul _
  have hdist (x) : dist (F x) 0 = dist x a / r := by
    simp [F, dist_eq_norm, norm_smul, abs_of_pos hr, div_eq_inv_mul]
  have hsupport : tsupport (φ ∘ F) ⊆ closedBall a ((3 / 2) * r) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    have hx' : F x ∈ support φ := hx
    rw [hsupp, mem_ball, hdist] at hx'
    exact ((div_lt_iff₀ hr).mp hx').le
  refine ⟨φ ∘ F, hφ.comp hF, (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure hsupport, hsupport.trans (closedBall_subset_ball (by linarith)), ?_, ?_, ?_⟩
  · exact fun x ↦ hval (mem_range_self (F x))
  · intro x hx
    apply (hone _).mp
    rw [mem_closedBall, hdist, div_le_iff₀ hr, one_mul]
    exact hx
  · intro x
    have hdF : HasFDerivAt F (r⁻¹ • ContinuousLinearMap.id ℝ _) x :=
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).const_smul r⁻¹
    have hgrad : cellGradient (φ ∘ F) x = r⁻¹ • cellGradient φ (F x) := by
      ext i
      simp only [cellGradient_apply, PiLp.smul_apply, smul_eq_mul]
      rw [(((hφ.differentiable (by simp) _).hasFDerivAt).comp x hdF).fderiv]
      simp
    rw [hgrad, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hnorm _) (inv_nonneg.mpr hr.le)

end PDELib.Elliptic
