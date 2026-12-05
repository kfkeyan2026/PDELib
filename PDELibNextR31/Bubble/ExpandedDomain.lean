import PDELibNextR31.Bubble.ExpandedCutoff
import PDELibNextR29.Bubble.SmoothBubbleSource

/-!
# Expanded cutoff sections with the unchanged physical moment constraints

Original private PDELib R31 proofs by OpenAI Codex /root, adapting the accepted
R29 SmoothBubbleDomain and SmoothBubbleSource proofs (OpenAI Codex (contributor smooth_basis_r29) and /physical_sources_r29). The radius parameter is
independent of the actual Jacobi bubble scale. The original moment functionals
are preserved, not replaced by an assumed splitting. Boundary and Poisson
identities require the larger actual support ball to lie inside the original
domain. All inherited PDELib, Mathlib and DifferentialGeometry credits and
license notices remain in force. Personal research use only; no publication.
-/
noncomputable section
open Set Metric MeasureTheory
namespace PDELibNextR31.ExpandedDomain
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR28.BubbleMomentDomain (moment moments)
open ExpandedCutoff

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

/-- The old physical moment ball fits whenever the enlarged support ball fits. -/
theorem old_ball_subset (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR1 : 1≤R) (ξ : ℂ)
    (hball : closedBall ξ (2*((R*δ)*Real.exp 1))⊆D.region) :
    closedBall ξ (2*(δ*Real.exp 1))⊆D.region := by
  apply Set.Subset.trans (Metric.closedBall_subset_closedBall ?_) hball
  have he := Real.exp_pos (1:ℝ)
  have hh := mul_nonneg (sub_nonneg.mpr hR1) (mul_nonneg hδ.le he.le)
  nlinarith

def basisMap (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) :
    C(closure D.region,ℝ) :=
  ⟨fun x => basis hδ hR ξ i x,(basis_continuous hδ hR ξ i).comp continuous_subtype_val⟩

@[simp] theorem basisMap_apply (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR : 0<R)
    (ξ : ℂ) (i : Fin 3) (x : closure D.region) :
    basisMap D hδ hR ξ i x=basis hδ hR ξ i x := rfl

theorem basisMap_norm (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) :
    ‖basisMap D hδ hR ξ i‖≤1 :=
  (ContinuousMap.norm_le _ (by norm_num)).mpr (fun x => basis_abs_le hδ hR ξ i x)

theorem moment_basis (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (hR1 : 1≤R)
    (ξ : ℂ) (hbase : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (i j : Fin 3) :
    moment D hδ ξ hbase i (basisMap D hδ hR ξ j)=if i=j then 1 else 0 := by
  rw [PDELibNextR28.BubbleMomentDomain.moment_eq_integral D hδ ξ hbase i _
    (basis hδ hR ξ j) (fun _ => rfl),basis_gram hδ hR hR1]
  by_cases hij : i=j
  · simp only [hij,↓reduceIte,inv_mul_cancel₀ (PDELibNextR28.BubbleMomentModes.gram_pos j).ne']
  · simp only [hij,↓reduceIte,mul_zero]

def sectionOperator (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) :
    (Fin 3→ℝ)→L[ℝ] C(closure D.region,ℝ) :=
  ∑ i : Fin 3,(ContinuousLinearMap.proj i).smulRight (basisMap D hδ hR ξ i)

theorem section_apply (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ)
    (a : Fin 3→ℝ) (x : closure D.region) :
    sectionOperator D hδ hR ξ a x=∑ i : Fin 3,a i*basis hδ hR ξ i x := by
  simp [sectionOperator,smul_eq_mul]

theorem moments_section (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (hR1 : 1≤R)
    (ξ : ℂ) (hbase : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (a : Fin 3→ℝ) :
    moments D hδ ξ hbase (sectionOperator D hδ hR ξ a)=a := by
  funext i
  simp [PDELibNextR28.BubbleMomentDomain.moments,sectionOperator,map_sum,map_smul,
    moment_basis D hδ hR hR1 ξ hbase]

theorem basisMap_mem_zeroTrace (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ)
    (hball : closedBall ξ (2*((R*δ)*Real.exp 1))⊆D.region) (i : Fin 3) :
    basisMap D hδ hR ξ i∈zeroTrace D := by
  change PDELibNextR24.HarmonicSpatialDerivative.boundaryTrace D (basisMap D hδ hR ξ i)=0
  ext x
  exact PDELibNextR29.SmoothBubbleSourcePoisson.boundary_zero_of_tsupport D
    ((basis_tsupport hδ hR ξ i).trans hball) x x.property

theorem section_mem_zeroTrace (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ)
    (hball : closedBall ξ (2*((R*δ)*Real.exp 1))⊆D.region) (a : Fin 3→ℝ) :
    sectionOperator D hδ hR ξ a∈zeroTrace D := by
  simp only [sectionOperator,sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  exact Submodule.sum_mem _ (fun i _ => (zeroTrace D).smul_mem (a i)
    (basisMap_mem_zeroTrace D hδ hR ξ hball i))

/-- The actual section bound is independent of both bubble scale and cutoff radius. -/
theorem section_norm (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) :
    ‖sectionOperator D hδ hR ξ‖≤3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [section_apply,Real.norm_eq_abs]
  calc
    _ ≤ ∑ i : Fin 3,|a i*basis hδ hR ξ i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3,‖a‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      calc
        _ ≤ |a i| * 1 := mul_le_mul_of_nonneg_left (basis_abs_le hδ hR ξ i x) (abs_nonneg _)
        _ ≤ ‖a‖ := by simpa using norm_le_pi_norm a i
    _ = _ := by simp

def sourceMap (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) :
    C(closure D.region,ℝ) :=
  PDELibNextR29.SmoothBubbleSourcePoisson.laplaceSource D (basis_smooth hδ hR ξ i 2)

@[simp] theorem sourceMap_apply (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ)
    (i : Fin 3) (x : closure D.region) : sourceMap D hδ hR ξ i x=source hδ hR ξ i x := rfl

theorem poisson_sourceMap (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ)
    (hball : closedBall ξ (2*((R*δ)*Real.exp 1))⊆D.region) (i : Fin 3) :
    poisson D (sourceMap D hδ hR ξ i)=basisMap D hδ hR ξ i :=
  PDELibNextR29.SmoothBubbleSourcePoisson.poisson_laplaceSource_of_tsupport D
    (basis_smooth hδ hR ξ i 2) ((basis_tsupport hδ hR ξ i).trans hball)

def sourceOperator (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) :
    (Fin 3→ℝ)→L[ℝ] C(closure D.region,ℝ) :=
  ∑ i : Fin 3,(ContinuousLinearMap.proj i).smulRight (sourceMap D hδ hR ξ i)

theorem source_apply (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ)
    (a : Fin 3→ℝ) (x : closure D.region) :
    sourceOperator D hδ hR ξ a x=∑ i : Fin 3,a i*source hδ hR ξ i x := by
  simp [sourceOperator,smul_eq_mul]

theorem poisson_sourceOperator (D : Domain) {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ)
    (hball : closedBall ξ (2*((R*δ)*Real.exp 1))⊆D.region) (a : Fin 3→ℝ) :
    poisson D (sourceOperator D hδ hR ξ a)=sectionOperator D hδ hR ξ a := by
  simp only [sourceOperator,sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply,map_sum,map_smul,poisson_sourceMap D hδ hR ξ hball,
    sectionOperator]

end PDELibNextR31.ExpandedDomain
