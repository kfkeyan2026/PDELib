import PDELibNextR28.Bubble.BubbleMomentFunctional
import PDELibNextR28.Bubble.BubbleMomentModes
import PDELibNextR17.Bubble.JacobiGram
import PDELibNextR17.Bubble.WeightMass

/-!
# A split actual three-moment space on a general original Dirichlet domain

Original private PDELib R28 proofs by OpenAI Codex (contributor bubble_moments_r28).
This transfers actual R11--R17 physical bubble moments to C(closure D), rather
than assuming an arbitrary supplied Banach-space complement. An explicit ball
containment puts the entire compact basis strictly inside the original domain.
The normalized moment map has a proved bounded right section taking values
in the original zero-trace space. The constants do not depend on scale/center.
This section splits moment coordinates; it is not a PDE right inverse.
R17 actual weight-mass and mode bounds are reused with explicit identification.
Retain inherited author/source notices and private research use only.
-/
noncomputable section
open Set Metric MeasureTheory
namespace PDELibNextR28.BubbleMomentDomain
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open BubbleMomentModes

theorem jacobi_eq_inherited (δ : ℝ) (ξ : ℂ) (i : Fin 3) :
    jacobi δ ξ i = PDELibNextR17.JacobiGram.mode i δ ξ := by
  funext x
  fin_cases i <;> simp [jacobi,PDELibNextR17.JacobiGram.mode]

theorem jacobi_abs_le {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) (x : ℂ) :
    |jacobi δ ξ i x|≤1 := by
  rw [jacobi_eq_inherited]
  exact PDELibNextR17.JacobiGram.mode_abs_le i hδ ξ x

theorem basis_abs_le {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) (x : ℂ) :
    |basis δ ξ i x|≤1 := by
  rw [basis,abs_mul,abs_of_nonneg (cutoff_bounds δ ξ x).1]
  exact (mul_le_mul_of_nonneg_left (jacobi_abs_le hδ ξ i x)
    (cutoff_bounds δ ξ x).1).trans (by simpa using (cutoff_bounds δ ξ x).2)

theorem weight_mass_le {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    (∫ x, ‖weight δ ξ i x‖)≤PDELibNextR17.WeightMass.mass :=
  PDELibNextR17.WeightMass.factor_mass_bound hδ ξ
    (jacobi_continuous hδ ξ i) (jacobi_abs_le hδ ξ i)

def basisMap (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    C(closure D.region,ℝ) :=
  ⟨fun x => basis δ ξ i x,(basis_continuous hδ ξ i).comp continuous_subtype_val⟩

@[simp] theorem basisMap_apply (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (i : Fin 3) (x : closure D.region) : basisMap D hδ ξ i x=basis δ ξ i x := rfl

theorem basisMap_norm (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    ‖basisMap D hδ ξ i‖≤1 :=
  (ContinuousMap.norm_le _ (by norm_num)).mpr (fun x => basis_abs_le hδ ξ i x)

theorem weight_local (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (i : Fin 3)
    (x : ℂ) (hx : x∉closure D.region) : weight δ ξ i x=0 := by
  apply weight_outer hδ ξ i
  by_contra hn
  apply hx
  apply subset_closure (hball ?_)
  simp only [mem_closedBall,dist_eq_norm]
  have hp : 0<δ*Real.exp 1 := mul_pos hδ (Real.exp_pos _)
  linarith [lt_of_not_ge hn]

def moment (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (i : Fin 3) :
    C(closure D.region,ℝ) →L[ℝ] ℝ :=
  (gram i)⁻¹ • BubbleMomentFunctional.functional D (weight_continuous hδ ξ i)
    (weight_compact hδ ξ i) (weight_local D hδ ξ hball i)

theorem moment_eq_integral (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (i : Fin 3)
    (u : C(closure D.region,ℝ)) (v : ℂ → ℝ)
    (hv : ∀ x : closure D.region,v x=u x) :
    moment D hδ ξ hball i u=(gram i)⁻¹*(∫ x,weight δ ξ i x*v x) := by
  change (gram i)⁻¹*BubbleMomentFunctional.integral D (weight δ ξ i) u=_
  rw [BubbleMomentFunctional.eq_ambient D (weight_local D hδ ξ hball i) u v hv]

theorem moment_basis (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (i j : Fin 3) :
    moment D hδ ξ hball i (basisMap D hδ ξ j)=if i=j then 1 else 0 := by
  rw [moment_eq_integral D hδ ξ hball i _ (basis δ ξ j) (fun _ => rfl),basis_gram hδ]
  by_cases hij : i=j
  · simp only [hij,↓reduceIte,inv_mul_cancel₀ (gram_pos j).ne']
  · simp only [hij,↓reduceIte,mul_zero]

def moments (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    C(closure D.region,ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi (moment D hδ ξ hball)

@[simp] theorem moments_apply (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (u : C(closure D.region,ℝ)) (i : Fin 3) :
    moments D hδ ξ hball u i=moment D hδ ξ hball i u := rfl

def sectionOperator (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    (Fin 3 → ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  ∑ i : Fin 3,(ContinuousLinearMap.proj i).smulRight (basisMap D hδ ξ i)

theorem section_apply (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (a : Fin 3 → ℝ) (x : closure D.region) :
    sectionOperator D hδ ξ a x=∑ i : Fin 3,a i*basis δ ξ i x := by
  simp [sectionOperator,smul_eq_mul]

/-- The split identity is derived from the actual computed positive Gram matrix. -/
theorem moments_section (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (a : Fin 3 → ℝ) :
    moments D hδ ξ hball (sectionOperator D hδ ξ a)=a := by
  funext i
  simp [moments,sectionOperator,map_sum,map_smul,moment_basis]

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

def momentsZeroTrace (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    zeroTrace D →L[ℝ] (Fin 3 → ℝ) :=
  (moments D hδ ξ hball).comp (zeroTrace D).subtypeL

theorem momentsZeroTrace_section (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (a : Fin 3 → ℝ) :
    momentsZeroTrace D hδ ξ hball (sectionZeroTrace D hδ ξ hball a)=a :=
  moments_section D hδ ξ hball a

end PDELibNextR28.BubbleMomentDomain
