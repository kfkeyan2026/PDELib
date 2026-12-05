import PDELibNextR17.Bubble.JacobiGram
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A genuine compact Jacobi section preserving the outer Dirichlet trace

Original private PDELib R17 implementation by OpenAI Codex /root.
The smooth cutoff is one on the actual moment-weight support. Consequently
the computed physical Gram matrix is unchanged, while every section vector
vanishes on the outer circle for T >= 2. Inherited authorship and personal
research-use restrictions remain applicable.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR17.JacobiSection
open JacobiGram

abbrev Space (δ T : ℝ) (ξ : ℂ) := C(Metric.closedBall ξ (δ*Real.exp T),ℝ)

def cutoff {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) : ContDiffBump ξ :=
  ⟨δ*Real.exp 1,δ*Real.exp 2,mul_pos hδ (Real.exp_pos _),
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) hδ⟩

def cutMode (i : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ x : ℂ) : ℝ :=
  cutoff hδ ξ x*mode i δ ξ x

theorem cutMode_continuous (i : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    Continuous (cutMode i hδ ξ) :=
  (cutoff hδ ξ).continuous.mul (mode_continuous i hδ ξ)

theorem cutMode_abs_le (i : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ x : ℂ) :
    |cutMode i hδ ξ x|≤1 := by
  rw [cutMode,abs_mul,abs_of_nonneg (cutoff hδ ξ).nonneg]
  exact (mul_le_mul_of_nonneg_left (mode_abs_le i hδ ξ x) (cutoff hδ ξ).nonneg).trans
    (by simpa using (cutoff hδ ξ).le_one)

theorem weight_cutMode (i j : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ x : ℂ) :
    weight i δ ξ x*cutMode j hδ ξ x=weight i δ ξ x*mode j δ ξ x := by
  by_cases hx : x∈Metric.closedBall ξ (δ*Real.exp 1)
  · have H : cutoff hδ ξ x=1 := (cutoff hδ ξ).one_of_mem_closedBall hx
    simp [cutMode,H]
  · have H : weight i δ ξ x=0 := by
      by_contra hn
      exact hx (weight_support i hδ ξ hn)
    simp [H]

theorem cutMode_pairing (i j : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    (∫x : ℂ,weight i δ ξ x*cutMode j hδ ξ x)=if i=j then gram i else 0 := by
  simp_rw [weight_cutMode]
  exact integral_pairing i j hδ ξ

theorem cutMode_pairing_integrable (i j : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    Integrable (fun x : ℂ => weight i δ ξ x*cutMode j hδ ξ x) := by
  simp_rw [weight_cutMode]
  exact density_integrable i j hδ ξ

theorem cutMode_trace (i : Fin 3) {δ T : ℝ} (hδ : 0<δ) (hT : 2≤T) (ξ : ℂ)
    {x : ℂ} (hx : ‖x-ξ‖=δ*Real.exp T) : cutMode i hδ ξ x=0 := by
  have H : cutoff hδ ξ x=0 := (cutoff hδ ξ).zero_of_le_dist (by
    change δ*Real.exp 2≤dist x ξ
    rw [dist_eq_norm,hx]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hT) hδ.le)
  simp [cutMode,H]

def basis (i : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ) : Space δ T ξ :=
  ⟨fun x => cutMode i hδ ξ x,(cutMode_continuous i hδ ξ).comp continuous_subtype_val⟩

theorem basis_norm (i : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ) :
    ‖basis i hδ ξ T‖≤1 := by
  apply (ContinuousMap.norm_le _ (by norm_num)).mpr
  intro x
  exact cutMode_abs_le i hδ ξ x

def sectionConstant : ℝ := ∑i : Fin 3,(gram i)⁻¹

theorem sectionConstant_nonneg : 0≤sectionConstant :=
  Finset.sum_nonneg (fun i _ => inv_nonneg.mpr (gram_pos i).le)

def sectionOperator {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ) :
    (Fin 3 → ℝ) →L[ℝ] Space δ T ξ :=
  ∑i : Fin 3,(ContinuousLinearMap.proj i).smulRight ((gram i)⁻¹ • basis i hδ ξ T)

theorem section_apply {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ) (a : Fin 3 → ℝ)
    (x : Metric.closedBall ξ (δ*Real.exp T)) :
    sectionOperator hδ ξ T a x=∑i : Fin 3,(a i*(gram i)⁻¹)*cutMode i hδ ξ x := by
  simp [sectionOperator,basis,smul_eq_mul,mul_assoc]

theorem section_trace {δ T : ℝ} (hδ : 0<δ) (hT : 2≤T) (ξ : ℂ) (a : Fin 3 → ℝ)
    (x : Metric.closedBall ξ (δ*Real.exp T)) (hx : ‖(x:ℂ)-ξ‖=δ*Real.exp T) :
    sectionOperator hδ ξ T a x=0 := by
  rw [section_apply]
  simp_rw [cutMode_trace _ hδ hT ξ hx,mul_zero]
  simp

theorem section_norm {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ) :
    ‖sectionOperator hδ ξ T‖≤sectionConstant := by
  apply ContinuousLinearMap.opNorm_le_bound _ sectionConstant_nonneg
  intro a
  apply (ContinuousMap.norm_le _ (mul_nonneg sectionConstant_nonneg (norm_nonneg a))).mpr
  intro x
  rw [section_apply,Real.norm_eq_abs]
  calc
    _ ≤ ∑i : Fin 3,|(a i*(gram i)⁻¹)*cutMode i hδ ξ x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑i : Fin 3,‖a‖*(gram i)⁻¹ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr (gram_pos i))]
      calc
        _ ≤ (|a i| * (gram i)⁻¹)*1 := mul_le_mul_of_nonneg_left (cutMode_abs_le i hδ ξ x) (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (gram_pos i).le))
        _ ≤ ‖a‖*(gram i)⁻¹ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (inv_nonneg.mpr (gram_pos i).le)
    _ = sectionConstant*‖a‖ := by rw [←Finset.mul_sum];unfold sectionConstant;ring

end PDELibNextR17.JacobiSection
