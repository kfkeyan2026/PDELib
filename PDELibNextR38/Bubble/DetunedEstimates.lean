import PDELibNextR38.Bubble.DetunedData

/-!
# Proved physical detuning bounds in the unchanged cubic source norm

Original private PDELib R38 proofs by OpenAI Codex (contributor detuning_r38).
The residual and coefficient estimates are derived from the accepted actual
Perron projection estimates and an exponential mean-value bound. Their smallness
is proved, rather than supplied as a field of a detuned model. The leading
coefficient bound remains 8 plus a small error. Retain inherited authors/licenses.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR38.DetunedEstimates
open PDELibNextR7.MovingProjection
open PDELibNextR36.SourceNorm
open PDELibNextR8.WeightedSource
open DetunedData

/-- Explicit geometric source constant for |σ|≤Mδ. -/
def detunedConstant (q M : ℝ) : ℝ := q+(8+q)*Real.exp 1*M

theorem detunedConstant_nonneg {q M : ℝ} (hq : 0≤q) (hM : 0≤M) :
    0≤detunedConstant q M := by unfold detunedConstant; positivity

/-- Actual exponential difference, from the accepted mean-value theorem. -/
theorem exp_sub_one_bound {δ M σ : ℝ} (hMδ : M*δ≤1) (hσ : |σ|≤M*δ) :
    |Real.exp σ-1|≤Real.exp 1*M*δ := by
  have H := PDELibNextR7.Nonlinear.Exponential.slope_bound (hσ.trans hMδ)
  change |Real.exp σ-1|≤Real.exp 1*|σ| at H
  apply H.trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hσ (Real.exp_pos 1).le

/-- The actual detuned residual, with arbitrary real detuning. -/
theorem defect_sourceNorm (D : Domain) {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region,‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (σ : ℝ) :
    sourceNorm D hδ ξ (defectMap D hδ hd hsep σ)≤residualConstant d R r*δ+
      (8+residualConstant d R r*δ)*|Real.exp σ-1| := by
  rw [defectMap_decompose]
  apply (sourceNorm_add_le D hδ ξ _ _).trans
  rw [sourceNorm_smul,abs_sub_comm]
  have hE := PDELibNextR37.ClosedProjectedEstimates.defect_sourceNorm D hδ hδ1 hd hr hsep houter hball
  have hA := PDELibNextR37.ClosedProjectedEstimates.coefficient_sourceNorm D hδ hδ1 hd hr hsep houter hball
  have H := mul_le_mul_of_nonneg_left hA (abs_nonneg (Real.exp σ-1))
  nlinarith

/-- Expanding Aσ=A+(exp σ−1)A preserves the sharp constant 8. -/
theorem coefficient_sourceNorm (D : Domain) {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region,‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (σ : ℝ) :
    sourceNorm D hδ ξ (coefficientMap D hδ hd hsep σ)≤8+residualConstant d R r*δ+
      (8+residualConstant d R r*δ)*|Real.exp σ-1| := by
  rw [coefficientMap_decompose]
  apply (sourceNorm_add_le D hδ ξ _ _).trans
  rw [sourceNorm_smul]
  have hA := PDELibNextR37.ClosedProjectedEstimates.coefficient_sourceNorm D hδ hδ1 hd hr hsep houter hball
  have H := mul_le_mul_of_nonneg_left hA (abs_nonneg (Real.exp σ-1))
  nlinarith

/-- Explicit uniform estimate for the new source error introduced by detuning. -/
theorem detuning_term_bound {δ q M σ : ℝ} (_hδ : 0<δ) (hq : 0≤q)
    (_hM : 0≤M) (hδle : δ≤1) (hMδ : M*δ≤1) (hσ : |σ|≤M*δ) :
    (8+q*δ)*|Real.exp σ-1|≤((8+q)*Real.exp 1*M)*δ := by
  have hqd : q*δ≤q := by nlinarith
  have he := exp_sub_one_bound hMδ hσ
  calc
    (8+q*δ)*|Real.exp σ-1| ≤ (8+q)*|Real.exp σ-1| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ (8+q)*(Real.exp 1*M*δ) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = ((8+q)*Real.exp 1*M)*δ := by ring

/-- Actual O(δ) defect in the uniformly controlled detuning region. -/
theorem defect_sourceNorm_small (D : Domain) {δ d R r M σ : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region,‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hM : 0≤M) (hδle : δ≤1)
    (hMδ : M*δ≤1) (hσ : |σ|≤M*δ) :
    sourceNorm D hδ ξ (defectMap D hδ hd hsep σ)≤
      detunedConstant (residualConstant d R r) M*δ := by
  have hq := residualConstant_nonneg d R r hd hr
  have H := defect_sourceNorm D hδ hδ1 hd hr hsep houter hball σ
  have he := detuning_term_bound hδ hq hM hδle hMδ hσ
  unfold detunedConstant
  nlinarith

/-- The detuned coefficient retains leading weighted bound 8. -/
theorem coefficient_sourceNorm_small (D : Domain) {δ d R r M σ : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region,‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hM : 0≤M) (hδle : δ≤1)
    (hMδ : M*δ≤1) (hσ : |σ|≤M*δ) :
    sourceNorm D hδ ξ (coefficientMap D hδ hd hsep σ)≤
      8+detunedConstant (residualConstant d R r) M*δ := by
  have hq := residualConstant_nonneg d R r hd hr
  have H := coefficient_sourceNorm D hδ hδ1 hd hr hsep houter hball σ
  have he := detuning_term_bound hδ hq hM hδle hMδ hσ
  unfold detunedConstant
  nlinarith

end PDELibNextR38.DetunedEstimates
