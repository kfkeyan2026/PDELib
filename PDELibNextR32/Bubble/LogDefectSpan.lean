import PDELibNextR32.Bubble.LogDefectBounds
import PDELibNextR32.Bubble.LogEnergySpan

/-!
# Actual finite-span logarithmic Jacobi error operator

Original private PDELib R32 proofs by OpenAI Codex (contributor log_defect_r32).
The operator below is the positively weighted actual Jacobi residual of the
same three-mode physical combination used in LogEnergySpan. Its norm is
estimated uniformly in all positive scales and moving centres. Smallness
holds in the critical quadratic source weight, not in an unspecified
stronger source space and not for an inverse on an infinite-dimensional
complement. Preserve inherited Mathlib, PDELib and DifferentialGeometry
source, author and license notices. Personal research use only; no external
publication or transmission.
-/
noncomputable section
set_option maxHeartbeats 2000000
open scoped Topology BoundedContinuousFunction
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid NormedSpace.toModule UniformSpace.toTopologicalSpace PseudoMetricSpace.toUniformSpace NormedAlgebra.toNormedSpace
open Filter InnerProductSpace
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR32.LogDefectSpan
open PDELibNextR28.EnergyJacobi (coefficient)
open PDELibNextR31.LogJacobi (basis)
open LogDefectBounds (weightedDefect errorBound)
open LogEnergySpan (combination)
open PDELibNextR29.CompactEnergyBubble (laplacian_finset_sum)

/-- The genuine Jacobi residual of the complete finite physical span. -/
def residual (δ T : ℝ) (ξ : ℂ) (a : Fin 3→ℝ) (z : ℂ) : ℝ :=
  -Laplacian.laplacian (combination δ T ξ a) z-coefficient δ ξ z*combination δ T ξ a z

theorem residual_sum {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (a : Fin 3→ℝ) (z : ℂ) :
    residual δ T ξ a z=∑ i : Fin 3,a i*LogDefect.defect δ T ξ i z := by
  have he : combination δ T ξ a=fun x => ∑ i : Fin 3,a i*basis δ T ξ i x :=
    funext (LogEnergySpan.combination_sum δ T ξ a)
  unfold residual
  rw [he,laplacian_finset_sum]
  · rw [←Finset.sum_neg_distrib,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change -Laplacian.laplacian (a i • basis δ T ξ i) z-
      coefficient δ ξ z*(a i*basis δ T ξ i z)=_
    rw [laplacian_smul (a i) (PDELibNextR31.LogJacobi.basis_smooth hδ hT ξ i 2).contDiffAt]
    simp only [smul_eq_mul,LogDefect.defect,LogDefect.source]
    ring
  · intro i
    exact contDiff_const.mul (PDELibNextR31.LogJacobi.basis_smooth hδ hT ξ i 2)

/-- The actual critical-weight source operator on the whole three-mode span. -/
def operator {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) :
    (Fin 3→ℝ)→L[ℝ] (ℂ →ᵇ ℝ) :=
  ∑ i : Fin 3,(ContinuousLinearMap.proj i).smulRight (weightedDefect hδ hT ξ i)

theorem operator_apply {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (a : Fin 3→ℝ) (z : ℂ) :
    operator hδ hT ξ a z=(δ^2+‖z-ξ‖^2)*residual δ T ξ a z := by
  rw [residual_sum hδ hT]
  simp only [operator,sum_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,
    smul_apply,
    LogDefectBounds.weightedDefect_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A true operator-norm estimate, rather than just three pointwise estimates. -/
theorem operator_norm_le {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) :
    ‖operator hδ hT ξ‖≤3*errorBound T := by
  have hb := LogDefectBounds.errorBound_nonneg hT
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  simp only [operator,sum_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply]
  calc
    _ ≤ ∑ i : Fin 3,‖a i • weightedDefect hδ hT ξ i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3,‖a‖*errorBound T := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm a i) (LogDefectBounds.weightedDefect_norm_le hδ hT ξ i)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

/-- Uniform finite-span source smallness along every positive scale/centre path. -/
theorem operator_norm_tendsto_zero {α : Type*} {l : Filter α}
    (δ T : α→ℝ) (ξ : α→ℂ) (hδ : ∀ a,0<δ a) (hT : ∀ a,0<T a)
    (hlim : Tendsto T l atTop) :
    Tendsto (fun a => ‖operator (hδ a) (hT a) (ξ a)‖) l (𝓝 0) := by
  have hb : Tendsto (fun a => 3*errorBound (T a)) l (𝓝 0) := by
    simpa using (LogDefectBounds.errorBound_tendsto_zero T hlim).const_mul 3
  exact squeeze_zero (fun a => ContinuousLinearMap.opNorm_nonneg _) (fun a => operator_norm_le (hδ a) (hT a) (ξ a)) hb

end PDELibNextR32.LogDefectSpan
