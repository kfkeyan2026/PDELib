import PDELibNextR29.Bubble.SmoothBubbleBasis
import PDELibNextR28.Bubble.BubbleMomentProjection

/-!
# A smooth physical three-moment section inside the original domain

Original private PDELib R29 proofs by OpenAI Codex (contributor smooth_basis_r29).
The bounded-section algebra reuses the accepted R28 construction by
OpenAI Codex (contributor bubble_moments_r28), replacing only its C0 basis by genuinely smooth
compact physical modes. The moment functionals and their normalisations are
unchanged. Exact split identities, original zero boundary trace, and uniform
section/projection bounds are proved for the actual functions. No supplied
PDE inverse or kernel classification is used. Retain all inherited Mathlib,
PDELib, author and license notices. Personal research use only.
-/
noncomputable section
open Set Metric MeasureTheory
namespace PDELibNextR29.SmoothBubbleDomain
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR28.BubbleMomentDomain (moment moments momentsZeroTrace)
open SmoothBubbleBasis

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

/-- The actual smooth plane basis restricted to the original closure. -/
def basisMap (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    C(closure D.region,ℝ) :=
  ⟨fun x => basis hδ ξ i x,(basis_continuous hδ ξ i).comp continuous_subtype_val⟩

@[simp] theorem basisMap_apply (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (i : Fin 3) (x : closure D.region) : basisMap D hδ ξ i x=basis hδ ξ i x := rfl

theorem basisMap_norm (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    ‖basisMap D hδ ξ i‖≤1 :=
  (ContinuousMap.norm_le _ (by norm_num)).mpr (fun x => basis_abs_le hδ ξ i x)

theorem moment_basis (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (i j : Fin 3) :
    moment D hδ ξ hball i (basisMap D hδ ξ j)=if i=j then 1 else 0 := by
  rw [PDELibNextR28.BubbleMomentDomain.moment_eq_integral D hδ ξ hball i _
    (basis hδ ξ j) (fun _ => rfl),basis_gram hδ]
  by_cases hij : i=j
  · simp only [hij,↓reduceIte,inv_mul_cancel₀ (PDELibNextR28.BubbleMomentModes.gram_pos j).ne']
  · simp only [hij,↓reduceIte,mul_zero]

/-- A genuine finite-rank section of the same physical moment map as R28. -/
def sectionOperator (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    (Fin 3 → ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  ∑ i : Fin 3,(ContinuousLinearMap.proj i).smulRight (basisMap D hδ ξ i)

theorem section_apply (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (a : Fin 3 → ℝ) (x : closure D.region) :
    sectionOperator D hδ ξ a x=∑ i : Fin 3,a i*basis hδ ξ i x := by
  simp [sectionOperator,smul_eq_mul]

/-- Exact physical split, inherited moments paired with the new smooth section. -/
theorem moments_section (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (a : Fin 3 → ℝ) :
    moments D hδ ξ hball (sectionOperator D hδ ξ a)=a := by
  funext i
  simp [PDELibNextR28.BubbleMomentDomain.moments,sectionOperator,map_sum,map_smul,moment_basis]

theorem basisMap_boundary (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (i : Fin 3)
    (x : frontier D.region) :
    basisMap D hδ ξ i ⟨x,frontier_subset_closure x.property⟩=0 := by
  apply basis_zero hδ ξ i
  have hx : (x:ℂ)∉D.region :=
    ((Set.ext_iff.mp D.isOpen.frontier_eq (x:ℂ)).mp x.property).2
  by_contra hn
  apply hx
  apply hball
  simpa only [mem_closedBall,dist_eq_norm] using (lt_of_not_ge hn).le

theorem basisMap_mem_zeroTrace (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (i : Fin 3) :
    basisMap D hδ ξ i∈zeroTrace D := by
  change PDELibNextR24.HarmonicSpatialDerivative.boundaryTrace D (basisMap D hδ ξ i)=0
  ext x
  exact basisMap_boundary D hδ ξ hball i x

theorem section_mem_zeroTrace (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (a : Fin 3 → ℝ) :
    sectionOperator D hδ ξ a∈zeroTrace D := by
  simp only [sectionOperator,sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  exact Submodule.sum_mem _ (fun i _ => (zeroTrace D).smul_mem (a i)
    (basisMap_mem_zeroTrace D hδ ξ hball i))

def sectionZeroTrace (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    (Fin 3 → ℝ) →L[ℝ] zeroTrace D :=
  (sectionOperator D hδ ξ).codRestrict (zeroTrace D) (section_mem_zeroTrace D hδ ξ hball)

theorem momentsZeroTrace_section (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (a : Fin 3 → ℝ) :
    momentsZeroTrace D hδ ξ hball (sectionZeroTrace D hδ ξ hball a)=a :=
  moments_section D hδ ξ hball a

/-- The same sharp-enough constant 3 works for every scale, centre and domain. -/
theorem section_norm (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    ‖sectionOperator D hδ ξ‖≤3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [section_apply,Real.norm_eq_abs]
  calc
    _ ≤ ∑ i : Fin 3,|a i*basis hδ ξ i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3,‖a‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      calc
        _ ≤ |a i| * 1 := mul_le_mul_of_nonneg_left (basis_abs_le hδ ξ i x) (abs_nonneg _)
        _ ≤ ‖a‖ := by simpa using norm_le_pi_norm a i
    _ = _ := by simp

def projection (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  1-(sectionOperator D hδ ξ).comp (moments D hδ ξ hball)

@[simp] theorem projection_apply (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (u : C(closure D.region,ℝ)) :
    projection D hδ ξ hball u=u-sectionOperator D hδ ξ (moments D hδ ξ hball u) := rfl

theorem moments_projection (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (u : C(closure D.region,ℝ)) :
    moments D hδ ξ hball (projection D hδ ξ hball u)=0 := by
  rw [projection_apply,map_sub,moments_section,sub_self]

theorem projection_idempotent (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (u : C(closure D.region,ℝ)) :
    projection D hδ ξ hball (projection D hδ ξ hball u)=projection D hδ ξ hball u := by
  rw [projection_apply,moments_projection,map_zero,sub_zero]

theorem projection_norm (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    ‖projection D hδ ξ hball‖≤PDELibNextR28.BubbleMomentProjection.projectionConstant := by
  unfold projection
  calc
    _ ≤ ‖(1 : C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ))‖+
      ‖(sectionOperator D hδ ξ).comp (moments D hδ ξ hball)‖ := norm_sub_le _ _
    _ ≤ 1+3*PDELibNextR28.BubbleMomentProjection.momentConstant := by
      apply add_le_add (ContinuousLinearMap.norm_id_le)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (section_norm D hδ ξ)
          (PDELibNextR28.BubbleMomentProjection.moments_norm D hδ ξ hball)
          (norm_nonneg _) (by norm_num))
    _ = _ := rfl

/-- The projected function retains every original boundary value. -/
theorem projection_boundary (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (u : C(closure D.region,ℝ)) (x : frontier D.region) :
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

theorem sectionZeroTrace_norm (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    ‖sectionZeroTrace D hδ ξ hball‖≤3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  exact (sectionOperator D hδ ξ).le_of_opNorm_le (section_norm D hδ ξ) a

end PDELibNextR29.SmoothBubbleDomain
