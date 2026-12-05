import PDELibNextR31.Bubble.LogJacobi
import PDELibNextR29.Bubble.SmoothBubbleSource

/-!
# Logarithmic cutoff sections on the original bounded domain

Original R32 proofs/adaptation by OpenAI Codex /root of R31 ExpandedDomain
and LogJacobi (OpenAI Codex authors). The actual logarithmic support, physical
moments, negative Laplacian and original-domain Poisson response are retained.
No right inverse on the infinite-dimensional complement is assumed or claimed.
All inherited PDELib, Mathlib and DifferentialGeometry author/license notices
remain in force. Personal research use only; no publication or transmission.
-/
noncomputable section
open Set Metric MeasureTheory
namespace PDELibNextR32.LogDomain
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR28.BubbleMomentDomain (moment moments)
open PDELibNextR31.LogJacobi

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

theorem basis_abs_le {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) (z : ℂ) :
    |basis δ T ξ i z|≤1 := by
  rw [basis,cutoff,abs_mul,abs_of_nonneg (PDELibNextR31.LogCutoff.cutoff_nonneg _ _ _ _)]
  exact (mul_le_mul_of_nonneg_left
    (PDELibNextR28.BubbleMomentDomain.jacobi_abs_le hδ ξ i z)
    (PDELibNextR31.LogCutoff.cutoff_nonneg _ _ _ _)).trans
      (by simpa using PDELibNextR31.LogCutoff.cutoff_le_one (δ*Real.exp 1) T ξ z)

def basisMap (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3) :
    C(closure D.region,ℝ) :=
  ⟨fun x => basis δ T ξ i x,((basis_smooth hδ hT ξ i 0).continuous).comp continuous_subtype_val⟩

@[simp] theorem basisMap_apply (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (i : Fin 3) (x : closure D.region) :
    basisMap D hδ hT ξ i x=basis δ T ξ i x := rfl

theorem basisMap_norm (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3) :
    ‖basisMap D hδ hT ξ i‖≤1 :=
  (ContinuousMap.norm_le _ (by norm_num)).mpr (fun x => basis_abs_le hδ ξ i x)

theorem moment_basis (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (hbase : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (i j : Fin 3) :
    moment D hδ ξ hbase i (basisMap D hδ hT ξ j)=if i=j then 1 else 0 := by
  rw [PDELibNextR28.BubbleMomentDomain.moment_eq_integral D hδ ξ hbase i _
    (basis δ T ξ j) (fun _ => rfl),basis_gram hδ hT]
  by_cases hij : i=j
  · simp only [hij,↓reduceIte,inv_mul_cancel₀ (PDELibNextR28.BubbleMomentModes.gram_pos j).ne']
  · simp only [hij,↓reduceIte,mul_zero]

def sectionOperator (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) :
    (Fin 3→ℝ)→L[ℝ] C(closure D.region,ℝ) :=
  ∑ i : Fin 3,(ContinuousLinearMap.proj i).smulRight (basisMap D hδ hT ξ i)

theorem section_apply (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (a : Fin 3→ℝ) (x : closure D.region) :
    sectionOperator D hδ hT ξ a x=∑ i : Fin 3,a i*basis δ T ξ i x := by
  simp [sectionOperator,smul_eq_mul]

theorem moments_section (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (hbase : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) (a : Fin 3→ℝ) :
    moments D hδ ξ hbase (sectionOperator D hδ hT ξ a)=a := by
  funext i
  simp [PDELibNextR28.BubbleMomentDomain.moments,sectionOperator,map_sum,map_smul,
    moment_basis D hδ hT ξ hbase]

theorem basisMap_mem_zeroTrace (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (hball : closedBall ξ (((δ*Real.exp 1)*Real.exp T))⊆D.region) (i : Fin 3) :
    basisMap D hδ hT ξ i∈zeroTrace D := by
  change PDELibNextR24.HarmonicSpatialDerivative.boundaryTrace D (basisMap D hδ hT ξ i)=0
  ext x
  exact PDELibNextR29.SmoothBubbleSourcePoisson.boundary_zero_of_tsupport D
    ((basis_tsupport hδ hT ξ i).trans hball) x x.property

theorem section_mem_zeroTrace (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (hball : closedBall ξ (((δ*Real.exp 1)*Real.exp T))⊆D.region) (a : Fin 3→ℝ) :
    sectionOperator D hδ hT ξ a∈zeroTrace D := by
  simp only [sectionOperator,sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  exact Submodule.sum_mem _ (fun i _ => (zeroTrace D).smul_mem (a i)
    (basisMap_mem_zeroTrace D hδ hT ξ hball i))

/-- The section bound is independent of scale, logarithmic width and centre. -/
theorem section_norm (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) :
    ‖sectionOperator D hδ hT ξ‖≤3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [section_apply,Real.norm_eq_abs]
  calc
    _ ≤ ∑ i : Fin 3,|a i*basis δ T ξ i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3,‖a‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      calc
        _ ≤ |a i| * 1 := mul_le_mul_of_nonneg_left (basis_abs_le hδ ξ i x) (abs_nonneg _)
        _ ≤ ‖a‖ := by simpa using norm_le_pi_norm a i
    _ = _ := by simp

def sourceMap (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i : Fin 3) :
    C(closure D.region,ℝ) :=
  PDELibNextR29.SmoothBubbleSourcePoisson.laplaceSource D (basis_smooth hδ hT ξ i 2)

@[simp] theorem sourceMap_apply (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (i : Fin 3) (x : closure D.region) : sourceMap D hδ hT ξ i x=-Laplacian.laplacian (basis δ T ξ i) x := rfl

theorem poisson_sourceMap (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (hball : closedBall ξ (((δ*Real.exp 1)*Real.exp T))⊆D.region) (i : Fin 3) :
    poisson D (sourceMap D hδ hT ξ i)=basisMap D hδ hT ξ i :=
  PDELibNextR29.SmoothBubbleSourcePoisson.poisson_laplaceSource_of_tsupport D
    (basis_smooth hδ hT ξ i 2) ((basis_tsupport hδ hT ξ i).trans hball)

def sourceOperator (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) :
    (Fin 3→ℝ)→L[ℝ] C(closure D.region,ℝ) :=
  ∑ i : Fin 3,(ContinuousLinearMap.proj i).smulRight (sourceMap D hδ hT ξ i)

theorem source_apply (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (a : Fin 3→ℝ) (x : closure D.region) :
    sourceOperator D hδ hT ξ a x=∑ i : Fin 3,a i*-Laplacian.laplacian (basis δ T ξ i) x := by
  simp [sourceOperator,smul_eq_mul]

theorem poisson_sourceOperator (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (hball : closedBall ξ (((δ*Real.exp 1)*Real.exp T))⊆D.region) (a : Fin 3→ℝ) :
    poisson D (sourceOperator D hδ hT ξ a)=sectionOperator D hδ hT ξ a := by
  simp only [sourceOperator,sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply,map_sum,map_smul,poisson_sourceMap D hδ hT ξ hball,
    sectionOperator]

end PDELibNextR32.LogDomain
