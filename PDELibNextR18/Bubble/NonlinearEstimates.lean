import PDELibNextR18.Bubble.NonlinearCorrection

/-!
# Stability and quadratic error of the actual local exponential correction

Original private PDELib R18 proofs by OpenAI Codex /nonlinear_r18.
The estimates concern the fixed point of the actual constructed Green solver,
not an arbitrary asserted inverse or arbitrary weak PDE solution. They retain
the physical weighted source and the uniform local inverse constant. Preserve
inherited authorship and personal research-use restrictions.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR18.NonlinearEstimates
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8.WeightedSource
open PDELibNextR7.Nonlinear.Exponential
open PDELibNextR17
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16.FullLinear (inverseConstant inverseConstant_nonneg)
open NonlinearCorrection

theorem contraction_bound (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T) :
    ‖operator D hδ ξ hball hr hT‖*‖-NonlinearCoefficient.coefficient D hδ ξ‖*
      Real.exp 1*radius≤1/2 := by
  apply le_trans _ radius_contraction
  rw [norm_neg]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul (operator_norm D hδ ξ hball hr hT)
        (NonlinearCoefficient.coefficient_norm D hδ ξ) (norm_nonneg _) inverseConstant_nonneg)
      (Real.exp_pos 1).le) radius_pos.le

/-- Every fixed point in the actual contraction ball has the same quantitative bound. -/
theorem correction_bound (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤radius)
    (H : u=operator D hδ ξ hball hr hT (source D hδ ξ S u (hu.trans radius_le_one))) :
    ‖u‖≤2*inverseConstant*‖S‖ := by
  let L := operator D hδ ξ hball hr hT
  let c := -NonlinearCoefficient.coefficient D hδ ξ
  have E : u=L S+L (nonlinearMap c u (hu.trans radius_le_one)) := by
    simpa only [source,map_add,NonlinearCoefficient.nonlinear,L,c] using H
  have hn := correction_norm radius_le_one L c (L S) u hu
    (contraction_bound D hδ ξ hball hr hT) E
  exact hn.trans (by nlinarith [L.le_of_opNorm_le (operator_norm D hδ ξ hball hr hT) S])

/-- Quantitative source stability for the actual local nonlinear fixed points. -/
theorem source_stability (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S Q u v : Space D) (hu : ‖u‖≤radius) (hv : ‖v‖≤radius)
    (Hu : u=operator D hδ ξ hball hr hT (source D hδ ξ S u (hu.trans radius_le_one)))
    (Hv : v=operator D hδ ξ hball hr hT (source D hδ ξ Q v (hv.trans radius_le_one))) :
    ‖u-v‖≤2*inverseConstant*‖S-Q‖ := by
  let L := operator D hδ ξ hball hr hT
  let c := -NonlinearCoefficient.coefficient D hδ ξ
  have Eu : u=L S+L (nonlinearMap c u (hu.trans radius_le_one)) := by
    simpa only [source,map_add,NonlinearCoefficient.nonlinear,L,c] using Hu
  have Ev : v=L Q+L (nonlinearMap c v (hv.trans radius_le_one)) := by
    simpa only [source,map_add,NonlinearCoefficient.nonlinear,L,c] using Hv
  have H := correction_stability radius_pos.le radius_le_one L c (L S) (L Q) u v hu hv
    (contraction_bound D hδ ξ hball hr hT) Eu Ev
  rw [←map_sub] at H
  exact H.trans (by nlinarith [L.le_of_opNorm_le (operator_norm D hδ ξ hball hr hT) (S-Q)])

/-- The error against the actual linear response is quadratic in the correction. -/
theorem linear_error (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1)
    (H : u=operator D hδ ξ hball hr hT (source D hδ ξ S u hu)) :
    ‖u-operator D hδ ξ hball hr hT S‖≤ inverseConstant*8*Real.exp 1*‖u‖^2 := by
  let L := operator D hδ ξ hball hr hT
  have E : u-L S=L (NonlinearCoefficient.nonlinear D hδ ξ u hu) := by
    calc
      u-L S=L (source D hδ ξ S u hu)-L S := congrArg (fun v => v-L S) H
      _ = _ := by rw [source,map_add,add_sub_cancel_left]
  change ‖u-L S‖≤_
  rw [E]
  exact (L.le_of_opNorm_le (operator_norm D hδ ξ hball hr hT) _).trans
    (by
      simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left
        (NonlinearCoefficient.nonlinear_quadratic D hδ ξ u hu) inverseConstant_nonneg))

/-- The true nonlinear correction differs from its linear response by O(‖S‖²),
with one constant independent of the allowed center, scale, and disk parameter. -/
theorem linear_error_source (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤radius)
    (H : u=operator D hδ ξ hball hr hT (source D hδ ξ S u (hu.trans radius_le_one))) :
    ‖u-operator D hδ ξ hball hr hT S‖≤32*inverseConstant^3*Real.exp 1*‖S‖^2 := by
  have hb := correction_bound D hδ ξ hball hr hT S u hu H
  have hC := inverseConstant_nonneg
  have hs : ‖u‖^2≤(2*inverseConstant*‖S‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb
  have hc : 0≤ inverseConstant*8*Real.exp 1 := by
    have _ := inverseConstant_nonneg
    positivity
  exact (linear_error D hδ ξ hball hr hT S u (hu.trans radius_le_one) H).trans
    ((mul_le_mul_of_nonneg_left hs hc).trans_eq (by ring))

/-- The kernel-valued correction carries exactly the physical supremum norm. -/
theorem kernel_norm (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1)
    (H : u=operator D hδ ξ hball hr hT (source D hδ ξ S u hu)) :
    ‖kernelValue D hδ ξ hball hr hT S u hu‖=‖u‖ := by
  have hsub : closedBall ξ (δ*Real.exp T)⊆D.region := (closedBall_subset_closedBall hr).trans hball
  have E := congrArg norm (fixedpoint_extension D hδ ξ hball hr hT S u hu H)
  rw [ZeroExtension.operator_norm_eq D δ T ξ hsub] at E
  exact E.symm

end PDELibNextR18.NonlinearEstimates
