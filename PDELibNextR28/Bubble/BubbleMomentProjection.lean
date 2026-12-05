import PDELibNextR28.Bubble.BubbleMomentDomain
import PDELibNextR17.Bubble.SplitComplement

/-!
# Uniformly bounded actual moment projection preserving original Dirichlet trace

Original private PDELib R28 proofs by OpenAI Codex (contributor bubble_moments_r28).
The norm constants are proved independent of moving center and positive scale.
The actual C(closure D) projection preserves each original boundary value and
its genuine zero-trace restriction has the computed moment kernel as range.
This is a moment projection, not a concentration-uniform Jacobi inverse.
Reuse R17 SplitComplement and physical weight mass, retaining all inherited
author/source notices. Private research use only; no external publication.
-/
noncomputable section
open Set Metric MeasureTheory
namespace PDELibNextR28.BubbleMomentProjection
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open BubbleMomentDomain BubbleMomentModes
open PDELibNextR17

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

def momentConstant : ℝ := ∑ i : Fin 3,(gram i)⁻¹*PDELibNextR17.WeightMass.mass

theorem momentConstant_nonneg : 0≤momentConstant :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (inv_nonneg.mpr (gram_pos i).le)
    PDELibNextR17.WeightMass.mass_nonneg)

theorem moment_norm (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (i : Fin 3) :
    ‖moment D hδ ξ hball i‖≤(gram i)⁻¹*PDELibNextR17.WeightMass.mass := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
    (inv_nonneg.mpr (gram_pos i).le) PDELibNextR17.WeightMass.mass_nonneg)
  intro u
  change ‖(gram i)⁻¹*BubbleMomentFunctional.integral D (weight δ ξ i) u‖≤_
  rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (gram_pos i).le)]
  calc
    _ ≤ (gram i)⁻¹*((∫ x,‖weight δ ξ i x‖)*‖u‖) :=
      mul_le_mul_of_nonneg_left (BubbleMomentFunctional.norm_integral_le D
        (weight_continuous hδ ξ i) (weight_compact hδ ξ i) u)
          (inv_nonneg.mpr (gram_pos i).le)
    _ ≤ (gram i)⁻¹*(PDELibNextR17.WeightMass.mass*‖u‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (weight_mass_le hδ ξ i) (norm_nonneg _)) (inv_nonneg.mpr (gram_pos i).le)
    _ = _ := by ring

theorem moments_norm (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    ‖moments D hδ ξ hball‖≤momentConstant := by
  apply ContinuousLinearMap.norm_pi_le_of_le _ momentConstant_nonneg
  intro i
  apply (moment_norm D hδ ξ hball i).trans
  exact Finset.single_le_sum (fun j _ => mul_nonneg
    (inv_nonneg.mpr (gram_pos j).le) PDELibNextR17.WeightMass.mass_nonneg)
      (Finset.mem_univ i)

theorem section_norm (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    ‖sectionOperator D hδ ξ‖≤3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [section_apply,Real.norm_eq_abs]
  calc
    _ ≤ ∑ i : Fin 3,|a i*basis δ ξ i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3,‖a‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (basis_abs_le hδ ξ i x) (abs_nonneg _)).trans
        (by simpa only [mul_one,Real.norm_eq_abs] using norm_le_pi_norm a i)
    _ = 3*‖a‖ := by simp

def projection (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  SplitComplement.projection (moments D hδ ξ hball) (sectionOperator D hδ ξ)

@[simp] theorem projection_apply (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (u : C(closure D.region,ℝ)) :
    projection D hδ ξ hball u=u-sectionOperator D hδ ξ (moments D hδ ξ hball u) := rfl

theorem moments_projection (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (u : C(closure D.region,ℝ)) :
    moments D hδ ξ hball (projection D hδ ξ hball u)=0 :=
  SplitComplement.moment_projection _ _ (moments_section D hδ ξ hball) u

theorem projection_idempotent (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (u : C(closure D.region,ℝ)) :
    projection D hδ ξ hball (projection D hδ ξ hball u)=projection D hδ ξ hball u :=
  SplitComplement.projection_idempotent _ _ (moments_section D hδ ξ hball) u

theorem projection_boundary (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (u : C(closure D.region,ℝ))
    (x : frontier D.region) :
    projection D hδ ξ hball u ⟨x,frontier_subset_closure x.property⟩=
      u ⟨x,frontier_subset_closure x.property⟩ := by
  change u _-sectionOperator D hδ ξ (moments D hδ ξ hball u) _=u _
  have H := section_mem_zeroTrace D hδ ξ hball (moments D hδ ξ hball u)
  change PDELibNextR24.HarmonicSpatialDerivative.boundaryTrace D
    (sectionOperator D hδ ξ (moments D hδ ξ hball u))=0 at H
  have E := congrArg (fun f : C(frontier D.region,ℝ) => f x) H
  change sectionOperator D hδ ξ (moments D hδ ξ hball u) _=0 at E
  rw [E,sub_zero]

theorem projection_mem_zeroTrace (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    {u : C(closure D.region,ℝ)} (hu : u∈zeroTrace D) :
    projection D hδ ξ hball u∈zeroTrace D :=
  (zeroTrace D).sub_mem hu (section_mem_zeroTrace D hδ ξ hball _)

def projectionConstant : ℝ := 1+3*momentConstant

theorem projection_norm (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    ‖projection D hδ ξ hball‖≤projectionConstant := by
  apply (SplitComplement.projection_norm_bound _ _).trans
  exact add_le_add le_rfl (mul_le_mul (section_norm D hδ ξ)
    (moments_norm D hδ ξ hball) (norm_nonneg _) (by norm_num))

theorem momentsZeroTrace_norm (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    ‖momentsZeroTrace D hδ ξ hball‖≤momentConstant := by
  apply ContinuousLinearMap.opNorm_le_bound _ momentConstant_nonneg
  intro u
  exact (moments D hδ ξ hball).le_of_opNorm_le (moments_norm D hδ ξ hball) u

theorem sectionZeroTrace_norm (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    ‖sectionZeroTrace D hδ ξ hball‖≤3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  exact (sectionOperator D hδ ξ).le_of_opNorm_le (section_norm D hδ ξ) a

end PDELibNextR28.BubbleMomentProjection
