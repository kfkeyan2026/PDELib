import PDELibNextR29.Bubble.SmoothBubbleParameters
import PDELibNextR29.Bubble.SmoothBubbleSource
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Uniform physical-source size and genuine operator parameter continuity

Original private PDELib R29 proofs by OpenAI Codex (contributor smooth_parameters_r29).
The scale-dependent source bound is derived from actual compact C∞ profiles,
not imposed as a hypothesis. Continuity is in the uniform norm on the original
closed domain and then the operator norm of the actual coefficient-to-source
map. These results do not assert a concentration-uniform Jacobi inverse.
Preserve inherited PDELib, Mathlib and DifferentialGeometry source credits.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR29.SmoothBubbleSourceBounds
open PDELibNextR7.MovingProjection
open SmoothBubbleParameters SmoothBubbleSource

/-- The compact profile constant is independent of the original domain,
scale, moving centre and the selected physical Jacobi mode. -/
theorem exists_uniform_sourceMap_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (D : Domain) (δ : ℝ) (hδ : 0<δ) (ξ : ℂ) (i : Fin 3),
      ‖sourceMap D hδ ξ i‖≤C/δ^2 := by
  obtain ⟨C,hC,hbound⟩ := exists_common_source_bound
  refine ⟨C,hC,?_⟩
  intro D δ hδ ξ i
  exact (ContinuousMap.norm_le _ (div_nonneg hC (sq_nonneg δ))).mpr
    (fun x => hbound δ hδ ξ x i)

/-- Actual coefficient forcing costs at most C δ⁻² in the uniform source norm.
The finite C comes from the proved physical profile bounds. -/
theorem exists_uniform_sourceOperator_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (D : Domain) (δ : ℝ) (hδ : 0<δ) (ξ : ℂ),
      ‖sourceOperator D hδ ξ‖≤C/δ^2 := by
  obtain ⟨C,hC,hbound⟩ := exists_common_source_bound
  refine ⟨3*C,mul_nonneg (by norm_num) hC,?_⟩
  intro D δ hδ ξ
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [sourceOperator_apply]
  calc
    _ ≤ ∑ i : Fin 3,‖a i * source hδ ξ i x‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3,‖a‖*(C/δ^2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm a i) (hbound δ hδ ξ x i)
        (norm_nonneg _) (norm_nonneg _)
    _ = (3*C/δ^2)*‖a‖ := by simp; ring

/-- The actual basis restricted to the original domain moves in the Banach
uniform norm, not merely pointwise. -/
theorem basisMap_continuous (D : Domain) (i : Fin 3) :
    Continuous (fun p : PositiveParameter => SmoothBubbleDomain.basisMap D p.property p.val.2 i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : PositiveParameter × closure D.region =>
    SmoothBubbleBasis.basis q.1.property q.1.val.2 i q.2)
  have hm : Continuous (fun q : PositiveParameter × closure D.region => (q.1,(q.2:ℂ))) := by fun_prop
  exact Continuous.comp (f := fun q : PositiveParameter × closure D.region =>
    (q.1,(q.2:ℂ))) (basis_joint_continuous i) hm

/-- The genuine differentiated source also moves in the Banach uniform norm. -/
theorem sourceMap_continuous (D : Domain) (i : Fin 3) :
    Continuous (fun p : PositiveParameter => sourceMap D p.property p.val.2 i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : PositiveParameter × closure D.region =>
    -Laplacian.laplacian (SmoothBubbleBasis.basis q.1.property q.1.val.2 i) q.2)
  have hm : Continuous (fun q : PositiveParameter × closure D.region => (q.1,(q.2:ℂ))) := by fun_prop
  exact Continuous.comp (f := fun q : PositiveParameter × closure D.region =>
    (q.1,(q.2:ℂ))) (source_joint_continuous i) hm

theorem sectionOperator_continuous (D : Domain) :
    Continuous (fun p : PositiveParameter => SmoothBubbleDomain.sectionOperator D p.property p.val.2) := by
  unfold SmoothBubbleDomain.sectionOperator
  apply continuous_finsetSum
  intro i _
  exact ((ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) C(closure D.region,ℝ))
    (ContinuousLinearMap.proj i)).continuous.comp (basisMap_continuous D i)

/-- Source synthesis is continuous in the actual operator norm at positive scale. -/
theorem sourceOperator_continuous (D : Domain) :
    Continuous (fun p : PositiveParameter => sourceOperator D p.property p.val.2) := by
  unfold sourceOperator
  apply continuous_finsetSum
  intro i _
  exact ((ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) C(closure D.region,ℝ))
    (ContinuousLinearMap.proj i)).continuous.comp (sourceMap_continuous D i)

end PDELibNextR29.SmoothBubbleSourceBounds
