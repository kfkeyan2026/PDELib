import PDELibNextR50.Bubble.SourceDerivative
import PDELibNextR30.Bubble.ParameterDerivativeBoundsCompact
import PDELibNextR36.Bubble.SourceNorm

/-!
# Weighted actual source derivatives at the concentration scale

Original private PDELib R51 proofs by OpenAI Codex (contributor source_r51).
The cubic source weight is the original physical weight. Bounds follow from
compact support of the actual fixed source and its derivative, the exact
scale/centre derivative formula, and the actual source-operator synthesis.
No weighted derivative estimate, support estimate or PDE is assumed for the
actual source clients. All inherited PDELib, Mathlib and DifferentialGeometry
authorship and license notices remain in force. Personal research only.
-/
noncomputable section
open Set
open scoped ContDiff
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR51.WeightedSourceDerivative
open PDELibNextR7.MovingProjection (Domain sourceWeight)
open PDELibNextR30.ParameterDerivativeBounds
open PDELibNextR36.SourceNorm

/-- The fixed cubic weight in actual rescaled coordinates. -/
def profileWeight (y : ℂ) : ℝ := (Real.sqrt (1+‖y‖^2))^3

theorem profileWeight_nonneg (y : ℂ) : 0≤profileWeight y := by
  unfold profileWeight
  positivity

theorem profileWeight_continuous : Continuous profileWeight := by
  unfold profileWeight
  fun_prop

/-- Genuine compact C1 profiles and their derivatives admit weighted bounds. -/
theorem exists_weighted_profile_bounds {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0≤C ∧ ∀ y,
      profileWeight y*‖f y‖≤C ∧
      profileWeight y*‖fderiv ℝ f y‖≤C ∧
      profileWeight y*‖fderiv ℝ f y y‖≤C := by
  have hd := hf.continuous_fderiv (by norm_num)
  have hval : Continuous (fun y => profileWeight y*‖f y‖) :=
    profileWeight_continuous.mul hf.continuous.norm
  have hder : Continuous (fun y => profileWeight y*‖fderiv ℝ f y‖) :=
    profileWeight_continuous.mul hd.norm
  have hrad : Continuous (fun y => profileWeight y*‖fderiv ℝ f y‖*‖y‖) :=
    hder.mul continuous_norm
  have cval : HasCompactSupport (fun y => profileWeight y*‖f y‖) := hc.norm.mul_left
  have cder : HasCompactSupport (fun y => profileWeight y*‖fderiv ℝ f y‖) :=
    (hc.fderiv ℝ).norm.mul_left
  have crad : HasCompactSupport (fun y => profileWeight y*‖fderiv ℝ f y‖*‖y‖) :=
    cder.mul_right
  obtain ⟨A,hA⟩ := hval.bounded_above_of_compact_support cval
  obtain ⟨B,hB⟩ := hder.bounded_above_of_compact_support cder
  obtain ⟨R,hR⟩ := hrad.bounded_above_of_compact_support crad
  have hAn (y : ℂ) : profileWeight y*‖f y‖≤A := by
    calc
      _ = ‖profileWeight y*‖f y‖‖ := (Real.norm_of_nonneg
        (mul_nonneg (profileWeight_nonneg y) (norm_nonneg _))).symm
      _ ≤ A := hA y
  have hBn (y : ℂ) : profileWeight y*‖fderiv ℝ f y‖≤B := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (profileWeight_nonneg y) (norm_nonneg _))] using hB y
  have hRn (y : ℂ) : profileWeight y*‖fderiv ℝ f y‖*‖y‖≤R := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
      (mul_nonneg (profileWeight_nonneg y) (norm_nonneg _)) (norm_nonneg _))] using hR y
  refine ⟨max (max A B) (max R 0),(le_max_right R 0).trans (le_max_right _ _),?_⟩
  intro y
  refine ⟨(hAn y).trans ((le_max_left A B).trans (le_max_left _ _)),
    (hBn y).trans ((le_max_right A B).trans (le_max_left _ _)),?_⟩
  calc
    profileWeight y*‖fderiv ℝ f y y‖ ≤
        profileWeight y*(‖fderiv ℝ f y‖*‖y‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (profileWeight_nonneg y)
    _ = profileWeight y*‖fderiv ℝ f y‖*‖y‖ := by ring
    _ ≤ R := hRn y
    _ ≤ _ := (le_max_left R 0).trans (le_max_right _ _)

/-- Exact original weight at an arbitrary physical point. -/
theorem weight_point {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) :
    sourceWeight (δ^2) ξ z=δ^2*profileWeight (point (δ,ξ) z) := by
  have hz : PDELibNextR34.WeakRescaling.affine δ ξ (point (δ,ξ) z)=z := by
    simp only [PDELibNextR34.WeakRescaling.affine,point,smul_smul,
      mul_inv_cancel₀ hδ.ne',one_smul]
    abel
  rw [← hz]
  rw [PDELibNextR35.SourceWeightBlowup.weight_affine hδ]
  rw [hz]
  rfl

/-- Compact source profiles have true weighted scale/centre derivative O(δ⁻¹). -/
theorem exists_weighted_source_profile_bound {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0≤C ∧ ∀ (δ : ℝ) (_hδ : 0<δ) (ξ z : ℂ) (h : Parameter),
      sourceWeight (δ^2) ξ z *
        ‖fderiv ℝ (fun p : Parameter => sourceFamily f p z) (δ,ξ) h‖ ≤
          (C/δ)*‖h‖ := by
  obtain ⟨C,hC,hbound⟩ := exists_weighted_profile_bounds hf hc
  refine ⟨4*C,mul_nonneg (by norm_num) hC,?_⟩
  intro δ hδ ξ z h
  let y := point (δ,ξ) z
  let w := profileWeight y
  have hw : 0≤w := profileWeight_nonneg y
  have ha : w*‖2*h.1*f y‖≤2*‖h‖*C := by
    rw [norm_mul,norm_mul,show ‖(2:ℝ)‖=2 by norm_num]
    calc
      _ = 2*‖h.1‖*(w*‖f y‖) := by ring
      _ ≤ 2*‖h‖*C := mul_le_mul
        (mul_le_mul_of_nonneg_left (norm_fst_le h) (by norm_num))
        (hbound y).1 (mul_nonneg hw (norm_nonneg _)) (by positivity)
  have hb : w*‖h.1*fderiv ℝ f y y‖≤‖h‖*C := by
    rw [norm_mul]
    calc
      _ = ‖h.1‖*(w*‖fderiv ℝ f y y‖) := by ring
      _ ≤ ‖h‖*C := mul_le_mul (norm_fst_le h) (hbound y).2.2
        (mul_nonneg hw (norm_nonneg _)) (norm_nonneg _)
  have hd : w*‖fderiv ℝ f y h.2‖≤C*‖h‖ := by
    calc
      _ ≤ w*(‖fderiv ℝ f y‖*‖h.2‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hw
      _ = (w*‖fderiv ℝ f y‖)*‖h.2‖ := by ring
      _ ≤ C*‖h‖ := mul_le_mul (hbound y).2.1 (norm_snd_le h) (norm_nonneg _) hC
  have hall : w*‖2*h.1*f y+h.1*fderiv ℝ f y y+fderiv ℝ f y h.2‖≤4*C*‖h‖ := by
    have hn := mul_le_mul_of_nonneg_left (norm_add_le
      (2*h.1*f y+h.1*fderiv ℝ f y y) (fderiv ℝ f y h.2)) hw
    have hn' := mul_le_mul_of_nonneg_left (norm_add_le
      (2*h.1*f y) (h.1*fderiv ℝ f y y)) hw
    nlinarith
  rw [source_fderiv_apply (hf.differentiable (by norm_num)) _ hδ.ne']
  rw [norm_mul,norm_neg,norm_pow,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),weight_point hδ]
  change δ^2*w*(δ⁻¹^3*‖2*h.1*f y+h.1*fderiv ℝ f y y+fderiv ℝ f y h.2‖)≤_
  calc
    _ = δ⁻¹*(w*‖2*h.1*f y+h.1*fderiv ℝ f y y+fderiv ℝ f y h.2‖) := by
      field_simp
    _ ≤ δ⁻¹*(4*C*‖h‖) := mul_le_mul_of_nonneg_left hall (inv_nonneg.mpr hδ.le)
    _ = _ := by ring

/-- Each original PDE source profile enjoys the actual weighted derivative bound. -/
theorem exists_bubble_source_weighted_bound (i : Fin 3) :
    ∃ C : ℝ, 0≤C ∧ ∀ (δ : ℝ) (_hδ : 0<δ) (ξ z : ℂ) (h : Parameter),
      sourceWeight (δ^2) ξ z *
        ‖fderiv ℝ (fun p : Parameter =>
          PDELibNextR29.SmoothBubbleParameterSmooth.sourceFamily i (p,z)) (δ,ξ) h‖ ≤
          (C/δ)*‖h‖ := by
  exact exists_weighted_source_profile_bound
    (f:=PDELibNextR29.SmoothBubbleSource.source (by norm_num : (0:ℝ)<1) 0 i)
    ((PDELibNextR29.SmoothBubbleSource.source_smooth (by norm_num : (0:ℝ)<1) 0 i).of_le (by simp))
    (PDELibNextR29.SmoothBubbleSource.source_compact (by norm_num : (0:ℝ)<1) 0 i)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

/-- Evaluation of the actual Banach derivative at a physical point. -/
theorem sourceMap_fderiv_evaluation (D : Domain) (i : Fin 3) {p : Parameter}
    (hp : 0<p.1) (h : Parameter) (z : closure D.region) :
    fderiv ℝ (PDELibNextR30.BanachParametersBubble.sourceMap D i) p h z =
      fderiv ℝ (fun q : Parameter =>
        PDELibNextR29.SmoothBubbleParameterSmooth.sourceFamily i (q,(z:ℂ))) p h := by
  have hd := (ContinuousMap.evalCLM ℝ z).hasFDerivAt.comp p
    ((PDELibNextR30.BanachParametersBubble.sourceMap_contDiffAt D i hp).differentiableAt
      (by norm_num)).hasFDerivAt
  change HasFDerivAt (fun q : Parameter =>
    PDELibNextR29.SmoothBubbleParameterSmooth.sourceFamily i (q,(z:ℂ))) _ p at hd
  rw [hd.fderiv]
  rfl

/-- The original synthesized source derivative has weighted order
δ⁻¹, uniformly in the domain, centre, load, and direction. -/
theorem exists_sourceOperator_fderiv_weighted_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (D : Domain) (δ : ℝ) (hδ : 0<δ) (ξ : ℂ) (ℓ : ℝ)
      (h : PDELibNextR49.ResidualC1.Parameter) (a : Fin 3 → ℝ),
      sourceNorm D hδ ξ
        ((fderiv ℝ (PDELibNextR50.SourceDerivative.sourceOperator D) ((δ,ξ),ℓ) h) a) ≤
          (C/δ)*‖h.1‖*‖a‖ := by
  choose C hC hb using exists_bubble_source_weighted_bound
  refine ⟨∑ i,C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro D δ hδ ξ ℓ h a
  have hCs : 0≤∑ i,C i := Finset.sum_nonneg (fun i _ => hC i)
  apply sourceNorm_le D hδ ξ _ (by positivity)
  intro z
  rw [PDELibNextR50.SourceDerivative.sourceOperator_fderiv_geometry D hδ,
    PDELibNextR50.SourceDerivative.geometry_sourceOperator_fderiv_apply D hδ]
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  let W := sourceWeight (δ^2) ξ (z:ℂ)
  have hW : 0≤W := (weight_pos hδ ξ z).le
  have hsum := mul_le_mul_of_nonneg_left
    (norm_sum_le Finset.univ (fun i : Fin 3 => a i *
      fderiv ℝ (PDELibNextR30.BanachParametersBubble.sourceMap D i) (δ,ξ) h.1 z)) hW
  rw [Real.norm_eq_abs] at hsum
  apply hsum.trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i : Fin 3, (C i/δ)*‖h.1‖*‖a‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,sourceMap_fderiv_evaluation D i hδ]
      calc
        _ = ‖a i‖*(W*‖fderiv ℝ (fun p : Parameter =>
          PDELibNextR29.SmoothBubbleParameterSmooth.sourceFamily i (p,(z:ℂ))) (δ,ξ) h.1‖) := by ring
        _ ≤ ‖a‖*((C i/δ)*‖h.1‖) := mul_le_mul (norm_le_pi_norm a i)
          (hb i δ hδ ξ z h.1) (mul_nonneg hW (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
    _ = _ := by rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_div]

end PDELibNextR51.WeightedSourceDerivative
