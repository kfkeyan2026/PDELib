import PDELibNextR36.Bubble.SourceNorm
import PDELibNextR29.Bubble.SmoothBubbleSourceBounds

/-!
# Uniform original-weight bounds for the actual multiplier source synthesis

Original private PDELib R36 proofs by OpenAI Codex (contributor source_norm_r36).
The actual Q_i=-Δ(smoothMode_i) source is identified with its fixed compact
profile. Weight scaling cancels its inverse-square source scaling exactly;
the resulting uniform constant comes from the continuous compact profile.
No uniform source estimate or multiplier decay is assumed. Retain all
inherited authorship and licenses. Personal research use only.
-/
noncomputable section
open Set
namespace PDELibNextR36.SourceNormSynthesis
open PDELibNextR7.MovingProjection
open PDELibNextR29.SmoothBubbleSource
open PDELibNextR34.WeakRescaling (affine affine_inverse)
open SourceNorm

/-- Exact cancellation of source and original-weight scaling. -/
theorem weighted_source_scaling {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) (i : Fin 3) :
    sourceWeight (δ^2) ξ z*|source hδ ξ i z| =
      sourceWeight 1 0 (δ⁻¹ • (z-ξ))*
        |source (by norm_num : (0:ℝ)<1) 0 i (δ⁻¹ • (z-ξ))| := by
  have hW := PDELibNextR35.SourceWeightBlowup.weight_affine hδ ξ (δ⁻¹ • (z-ξ))
  rw [affine_inverse hδ] at hW
  have hW1 (y : ℂ) : sourceWeight 1 0 y=(Real.sqrt (1+‖y‖^2))^3 := by
    simp only [sourceWeight,sqDist,sub_zero,Real.sqrt_one,div_one]
  rw [←hW1] at hW
  have hQ : source hδ ξ i z=δ⁻¹^2*source (by norm_num : (0:ℝ)<1) 0 i (δ⁻¹ • (z-ξ)) :=
    PDELibNextR29.SmoothBubbleParameters.source_scaling hδ ξ z i
  rw [hW,hQ,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hd : δ≠0 := hδ.ne'
  field_simp

/-- The constant is obtained from actual compact smooth weighted sources. -/
theorem exists_uniform_source_bound :
    ∃ C : ℝ,0≤C ∧ ∀ (δ : ℝ) (hδ : 0<δ) (ξ z : ℂ) (i : Fin 3),
      sourceWeight (δ^2) ξ z*|source hδ ξ i z|≤C := by
  have hone : (0:ℝ)<1 := by norm_num
  have each (i : Fin 3) : ∃ C : ℝ,0≤C ∧ ∀z : ℂ,
      sourceWeight 1 0 z*|source hone 0 i z|≤C := by
    have hwc : Continuous (sourceWeight 1 0) := by simpa only [one_pow] using weight_continuous 1 0
    have hc : Continuous (fun z => sourceWeight 1 0 z*source hone 0 i z) :=
      hwc.mul (source_continuous hone 0 i)
    have hs : HasCompactSupport (fun z => sourceWeight 1 0 z*source hone 0 i z) :=
      (source_compact hone 0 i).mul_left
    obtain ⟨C,hC⟩ := hc.bounded_above_of_compact_support hs
    refine ⟨max C 0,le_max_right _ _,fun z => ?_⟩
    have hp : 0<sourceWeight 1 0 z := by simpa only [one_pow] using weight_pos hone 0 z
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos hp] using (hC z).trans (le_max_left C 0)
  choose C hC hb using each
  refine ⟨∑i : Fin 3,C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro δ hδ ξ z i
  rw [weighted_source_scaling hδ ξ z i]
  exact (hb i _).trans (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))

/-- Original cubic source norms of all actual multiplier sources are uniformly
bounded for every domain, positive scale, and moving centre. -/
theorem exists_uniform_sourceMap_bound :
    ∃ C : ℝ,0≤C ∧ ∀ (D : Domain) (δ : ℝ) (hδ : 0<δ) (ξ : ℂ) (i : Fin 3),
      sourceNorm D hδ ξ (sourceMap D hδ ξ i)≤C := by
  obtain ⟨C,hC,hb⟩ := exists_uniform_source_bound
  exact ⟨C,hC,fun D δ hδ ξ i => sourceNorm_le D hδ ξ _ hC (fun x => hb δ hδ ξ x i)⟩

/-- The actual finite-dimensional physical forcing map costs a scale- and
centre-independent constant in the original cubic source norm. -/
theorem exists_uniform_sourceOperator_bound :
    ∃ C : ℝ,0≤C ∧ ∀ (D : Domain) (δ : ℝ) (hδ : 0<δ) (ξ : ℂ) (a : Fin 3 → ℝ),
      sourceNorm D hδ ξ (sourceOperator D hδ ξ a)≤C*‖a‖ := by
  obtain ⟨C,hC,hb⟩ := exists_uniform_source_bound
  refine ⟨3*C,by positivity,?_⟩
  intro D δ hδ ξ a
  apply sourceNorm_le D hδ ξ _ (by positivity)
  intro x
  rw [sourceOperator_apply]
  have hw : 0≤sourceWeight (δ^2) ξ x := (weight_pos hδ ξ x).le
  calc
    _ ≤ sourceWeight (δ^2) ξ x*(∑i : Fin 3,|a i*source hδ ξ i x|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw
    _ = ∑i : Fin 3,|a i| *(sourceWeight (δ^2) ξ x*|source hδ ξ i x|) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul]
      ring
    _ ≤ ∑_i : Fin 3,‖a‖*C := by
      apply Finset.sum_le_sum
      intro i _
      have ha : |a i|≤‖a‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a i
      exact mul_le_mul ha (hb δ hδ ξ x i) (by positivity) (norm_nonneg _)
    _ = (3*C)*‖a‖ := by simp; ring

end PDELibNextR36.SourceNormSynthesis
