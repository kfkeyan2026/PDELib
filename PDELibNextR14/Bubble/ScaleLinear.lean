import PDELibNextR14.Bubble.ScaleLinearAlgebra

/-!
# Actual bounded linear scale-channel operator on the physical source space

Original private PDELib R14 proofs by OpenAI Codex, 2026. Linearity of a
Classically selected Tietze extension is not assumed: only its agreement on
contained circles is used. The target is continuous functions on the actual
closed interior disk, including the genuine finite center value. This is the
local radial scale channel, not a complete inverse on a noncircular domain.
Inherited PDELib/Mathlib authorship and private research scope are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR14.ScaleLinear
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR12.ScaleDomain (meanData mean_continuous)
open PDELibNextR13

/-- Physical superposition holds on every contained circle despite arbitrary
selected extensions outside the ball. -/
theorem mean_superposition (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S Q : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) (a b : ℝ) :
    meanData D hδ ξ (a • S+b • Q) hball t=
      a*meanData D hδ ξ S hball t+b*meanData D hδ ξ Q hball t := by
  have E (θ : ℝ) : extension D (sq_pos_of_pos hδ) ξ (a • S+b • Q) hball
      (circlePoint δ ξ t θ)=
      a*extension D (sq_pos_of_pos hδ) ξ S hball (circlePoint δ ξ t θ)+
      b*extension D (sq_pos_of_pos hδ) ξ Q hball (circlePoint δ ξ t θ) := by
    have hx := circle_inside hδ ξ hr ht θ
    rw [extension_agrees D (sq_pos_of_pos hδ) ξ (a • S+b • Q) hball ⟨_,hx⟩,
      extension_agrees D (sq_pos_of_pos hδ) ξ S hball ⟨_,hx⟩,
      extension_agrees D (sq_pos_of_pos hδ) ξ Q hball ⟨_,hx⟩]
    simp only [WeightedSource.decode,add_apply,
      smul_apply,smul_eq_mul]
    ring
  have cp : Continuous (fun θ => circlePoint δ ξ t θ) := by
    unfold circlePoint;fun_prop
  have is : IntervalIntegrable (fun θ => (δ*Real.exp t)^2*
      extension D (sq_pos_of_pos hδ) ξ S hball (circlePoint δ ξ t θ)) volume 0 (2*Real.pi) :=
    (continuous_const.mul ((extension D (sq_pos_of_pos hδ) ξ S hball).continuous.comp cp)).intervalIntegrable _ _
  have iq : IntervalIntegrable (fun θ => (δ*Real.exp t)^2*
      extension D (sq_pos_of_pos hδ) ξ Q hball (circlePoint δ ξ t θ)) volume 0 (2*Real.pi) :=
    (continuous_const.mul ((extension D (sq_pos_of_pos hδ) ξ Q hball).continuous.comp cp)).intervalIntegrable _ _
  unfold meanData angularSource
  simp only [mul_one,E,mul_add]
  have A (θ : ℝ) : (δ*Real.exp t)^2*(a*extension D (sq_pos_of_pos hδ) ξ S hball (circlePoint δ ξ t θ))+
      (δ*Real.exp t)^2*(b*extension D (sq_pos_of_pos hδ) ξ Q hball (circlePoint δ ξ t θ))=
      a*((δ*Real.exp t)^2*extension D (sq_pos_of_pos hδ) ξ S hball (circlePoint δ ξ t θ))+
      b*((δ*Real.exp t)^2*extension D (sq_pos_of_pos hδ) ξ Q hball (circlePoint δ ξ t θ)) := by ring
  simp_rw [A]
  rw [intervalIntegral.integral_add (is.const_mul a) (iq.const_mul b),
    intervalIntegral.integral_const_mul]
  simp_rw [intervalIntegral.integral_const_mul]
  ring

theorem field_superposition (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S Q : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : ScaleResolvent.threshold≤T) (a b : ℝ)
    {x : ℂ} (hx : x∈Metric.closedBall ξ (δ*Real.exp T)) :
    ScaleCartesian.field δ ξ T (meanData D hδ ξ (a • S+b • Q) hball) x=
      a*ScaleCartesian.field δ ξ T (meanData D hδ ξ S hball) x+
      b*ScaleCartesian.field δ ξ T (meanData D hδ ξ Q hball) x := by
  have ht1 : 1≤T := by linarith [ScaleResolvent.threshold_ge_eight]
  have he := fun (t : ℝ) (ht : t≤T) => mean_superposition D hδ ξ S Q hball hr ht a b
  have hg := mean_continuous D hδ ξ S hball
  have hq := mean_continuous D hδ ξ Q hball
  have ig := ScaleDomain.mean_integrable D hδ ξ S hball hr
  have iq := ScaleDomain.mean_integrable D hδ ξ Q hball hr
  by_cases heq : x=ξ
  · subst x
    simp only [ScaleCartesian.field_center]
    exact ScaleLinearAlgebra.innerValue_superposition ht1 he hg hq ig iq
  · simp only [ScaleCartesian.field_off_center δ ξ T _ heq]
    have hp : 0<‖x-ξ‖/δ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr heq)) hδ
    have H : ‖x-ξ‖≤δ*Real.exp T := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
    have ht : Real.log (‖x-ξ‖/δ)≤T :=
      (Real.log_le_iff_le_exp hp).mpr ((div_le_iff₀ hδ).mpr (by simpa only [mul_comm] using H))
    exact ScaleLinearAlgebra.solution_superposition ht1 ht he hg hq ig iq

theorem multiplier_superposition (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S Q : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : ScaleResolvent.threshold≤T) (a b : ℝ) :
    ScaleDomain.multiplier D hδ ξ (a • S+b • Q) hball T=
      a*ScaleDomain.multiplier D hδ ξ S hball T+b*ScaleDomain.multiplier D hδ ξ Q hball T :=
  ScaleLinearAlgebra.multiplier_superposition (by linarith [ScaleResolvent.threshold_ge_eight])
    (fun t ht => mean_superposition D hδ ξ S Q hball hr ht a b)
    (mean_continuous D hδ ξ S hball) (mean_continuous D hδ ξ Q hball)
    (ScaleDomain.mean_integrable D hδ ξ S hball hr) (ScaleDomain.mean_integrable D hδ ξ Q hball hr)

/-- Actual center-corrected field on the contained physical disk. -/
def continuousField (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (S : WeightedSource.Space D) : C(Metric.closedBall ξ (δ*Real.exp T),ℝ) where
  toFun x := ScaleCartesian.field δ ξ T (meanData D hδ ξ S hball) x
  continuous_toFun := (ScaleCartesian.physical_continuousOn_closedBall D hδ ξ S hball hr).domRestrict

/-- The field map is genuinely linear in the original physical source. -/
def linearField (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : ScaleResolvent.threshold≤T) :
    WeightedSource.Space D →ₗ[ℝ] C(Metric.closedBall ξ (δ*Real.exp T),ℝ) where
  toFun := continuousField D hδ ξ hball hr
  map_add' S Q := by
    ext x
    change ScaleCartesian.field δ ξ T (meanData D hδ ξ (S+Q) hball) x =
      ScaleCartesian.field δ ξ T (meanData D hδ ξ S hball) x+
      ScaleCartesian.field δ ξ T (meanData D hδ ξ Q hball) x
    simpa only [one_smul,one_mul] using field_superposition D hδ ξ S Q hball hr hT 1 1 x.property
  map_smul' a S := by
    ext x
    change ScaleCartesian.field δ ξ T (meanData D hδ ξ (a • S) hball) x =
      a*ScaleCartesian.field δ ξ T (meanData D hδ ξ S hball) x
    simpa only [zero_smul,add_zero,zero_mul,add_zero] using
      field_superposition D hδ ξ S (0:WeightedSource.Space D) hball hr hT a 0 x.property

theorem field_norm_bound (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : ScaleResolvent.threshold≤T) (S : WeightedSource.Space D) :
    ‖continuousField D hδ ξ hball hr S‖≤(5*ScaleUniform.inverseConstant)*‖S‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg (by norm_num) ScaleUniform.inverseConstant_pos.le) (norm_nonneg S))).mpr
  intro x
  exact ScaleCartesian.physical_bound D hδ ξ S hball hr hT x.property

/-- The constructed local radial inverse as an actual bounded linear map. -/
def solutionOperator (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : ScaleResolvent.threshold≤T) :
    WeightedSource.Space D →L[ℝ] C(Metric.closedBall ξ (δ*Real.exp T),ℝ) :=
  (linearField D hδ ξ hball hr hT).mkContinuous (5*ScaleUniform.inverseConstant)
    (field_norm_bound D hδ ξ hball hr hT)

@[simp] theorem solutionOperator_apply (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : ScaleResolvent.threshold≤T) (S : WeightedSource.Space D)
    (x : Metric.closedBall ξ (δ*Real.exp T)) :
    solutionOperator D hδ ξ hball hr hT S x=
      ScaleCartesian.field δ ξ T (meanData D hδ ξ S hball) x := rfl

theorem solutionOperator_norm (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : ScaleResolvent.threshold≤T) :
    ‖solutionOperator D hδ ξ hball hr hT‖≤5*ScaleUniform.inverseConstant :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (by norm_num) ScaleUniform.inverseConstant_pos.le) _

/-- The accompanying actual augmentation multiplier is linear. -/
def linearMultiplier (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : ScaleResolvent.threshold≤T) : WeightedSource.Space D →ₗ[ℝ] ℝ where
  toFun S := ScaleDomain.multiplier D hδ ξ S hball T
  map_add' S Q := by
    simpa only [one_smul,one_mul] using multiplier_superposition D hδ ξ S Q hball hr hT 1 1
  map_smul' a S := by
    simpa only [zero_smul,add_zero,zero_mul,smul_eq_mul,RingHom.id_apply] using
      multiplier_superposition D hδ ξ S (0:WeightedSource.Space D) hball hr hT a 0

/-- Bounded linear source-to-multiplier map for the same augmented equation. -/
def multiplierOperator (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : ScaleResolvent.threshold≤T) : WeightedSource.Space D →L[ℝ] ℝ :=
  (linearMultiplier D hδ ξ hball hr hT).mkContinuous (5*ScaleUniform.multiplierConstant)
    (fun S => ScaleDomain.multiplier_bound D hδ ξ S hball hr hT)

@[simp] theorem multiplierOperator_apply (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : ScaleResolvent.threshold≤T) (S : WeightedSource.Space D) :
    multiplierOperator D hδ ξ hball hr hT S=ScaleDomain.multiplier D hδ ξ S hball T := rfl

theorem multiplierOperator_norm (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : ScaleResolvent.threshold≤T) :
    ‖multiplierOperator D hδ ξ hball hr hT‖≤5*ScaleUniform.multiplierConstant :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (by norm_num) ScaleUniform.multiplierConstant_pos.le) _

/-- Quantitative stability for the actual whole physical disk field, including
its center, in the original weighted source norm. -/
theorem solutionOperator_stability (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : ScaleResolvent.threshold≤T) (S Q : WeightedSource.Space D) :
    ‖solutionOperator D hδ ξ hball hr hT S-solutionOperator D hδ ξ hball hr hT Q‖≤
      (5*ScaleUniform.inverseConstant)*‖S-Q‖ := by
  rw [←map_sub]
  exact field_norm_bound D hδ ξ hball hr hT (S-Q)

/-- The operator retains the actual zero boundary trace; no new boundary
condition is imposed on a different abstract solution. -/
theorem solutionOperator_trace (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : ScaleResolvent.threshold≤T) (S : WeightedSource.Space D)
    (x : Metric.closedBall ξ (δ*Real.exp T)) (hx : ‖(x:ℂ)-ξ‖=δ*Real.exp T) :
    solutionOperator D hδ ξ hball hr hT S x=0 :=
  ScaleCartesian.field_outer_trace hδ ξ hT _ hx

end PDELibNextR14.ScaleLinear
