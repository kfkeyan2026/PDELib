import PDELibNextR25.Bubble.DomainContinuousExtension
import PDELibNextR35.Bubble.SourceWeightBlowup

/-!
# The original cubic weighted source norm on the actual domain closure

Original private PDELib R36 proofs by OpenAI Codex (contributor source_norm_r36).
This is the uniform norm of multiplication by the actual R7 sourceWeight,
not a postulated bound or a replacement weight. The pointwise bound, algebra
and definiteness are proved from the continuous positive weight. Retain all
inherited PDELib, Mathlib and DifferentialGeometry authors and licenses.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set
namespace PDELibNextR36.SourceNorm
open PDELibNextR7.MovingProjection

theorem weight_continuous (δ : ℝ) (ξ : ℂ) : Continuous (sourceWeight (δ^2) ξ) := by
  unfold sourceWeight sqDist
  fun_prop

theorem weight_pos {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) : 0<sourceWeight (δ^2) ξ z := by
  unfold sourceWeight sqDist
  positivity

/-- Multiplication by the genuine original cubic source weight. -/
def weighted (D : Domain) {δ : ℝ} (_hδ : 0<δ) (ξ : ℂ)
    (f : C(closure D.region,ℝ)) : C(closure D.region,ℝ) :=
  ⟨fun x => sourceWeight (δ^2) ξ x*f x,
    ((weight_continuous δ ξ).comp continuous_subtype_val).mul f.continuous⟩

/-- Actual weighted uniform source norm; no a priori estimate is supplied. -/
def sourceNorm (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (f : C(closure D.region,ℝ)) : ℝ := ‖weighted D hδ ξ f‖

theorem sourceNorm_nonneg (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (f : C(closure D.region,ℝ)) : 0≤sourceNorm D hδ ξ f := norm_nonneg _

theorem weighted_pointwise (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (f : C(closure D.region,ℝ)) (x : closure D.region) :
    sourceWeight (δ^2) ξ x*|f x|≤sourceNorm D hδ ξ f := by
  have h := (weighted D hδ ξ f).norm_coe_le_norm x
  simpa only [weighted,ContinuousMap.coe_mk,sourceNorm,Real.norm_eq_abs,abs_mul,
    abs_of_pos (weight_pos hδ ξ x)] using h

theorem sourceNorm_le (D : Domain) {δ C : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (f : C(closure D.region,ℝ)) (hC : 0≤C)
    (hb : ∀x : closure D.region,sourceWeight (δ^2) ξ x*|f x|≤C) :
    sourceNorm D hδ ξ f≤C := by
  apply (ContinuousMap.norm_le _ hC).mpr
  intro x
  simpa only [weighted,ContinuousMap.coe_mk,Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos hδ ξ x)] using hb x

@[simp] theorem sourceNorm_zero (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    sourceNorm D hδ ξ 0=0 := by
  have h : weighted D hδ ξ 0=0 := by ext x; simp [weighted]
  simp only [sourceNorm,h,norm_zero]

theorem sourceNorm_add_le (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (f g : C(closure D.region,ℝ)) :
    sourceNorm D hδ ξ (f+g)≤sourceNorm D hδ ξ f+sourceNorm D hδ ξ g := by
  have h : weighted D hδ ξ (f+g)=weighted D hδ ξ f+weighted D hδ ξ g := by
    ext x
    simp only [weighted,ContinuousMap.coe_mk,ContinuousMap.add_apply,mul_add]
  simpa only [sourceNorm,h] using norm_add_le (weighted D hδ ξ f) (weighted D hδ ξ g)

theorem sourceNorm_smul (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (c : ℝ) (f : C(closure D.region,ℝ)) :
    sourceNorm D hδ ξ (c • f)=|c| *sourceNorm D hδ ξ f := by
  have h : weighted D hδ ξ (c • f)=c • weighted D hδ ξ f := by
    ext x
    simp only [weighted,ContinuousMap.coe_mk,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  simp only [sourceNorm,h,norm_smul,Real.norm_eq_abs]

@[simp] theorem sourceNorm_neg (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (f : C(closure D.region,ℝ)) : sourceNorm D hδ ξ (-f)=sourceNorm D hδ ξ f := by
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using sourceNorm_smul D hδ ξ (-1) f

@[simp] theorem sourceNorm_eq_zero_iff (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (f : C(closure D.region,ℝ)) : sourceNorm D hδ ξ f=0 ↔ f=0 := by
  constructor
  · intro h
    have hw : weighted D hδ ξ f=0 := norm_eq_zero.mp h
    ext x
    have hx := congrArg (fun g : C(closure D.region,ℝ) => g x) hw
    change sourceWeight (δ^2) ξ x*f x=0 at hx
    exact (mul_eq_zero.mp hx).resolve_left (weight_pos hδ ξ x).ne'
  · rintro rfl
    exact sourceNorm_zero D hδ ξ

end PDELibNextR36.SourceNorm
