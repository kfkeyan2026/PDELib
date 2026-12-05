import PDELibNextR15.Bubble.HighLinearSource

/-!
# The actual high-channel inverse as a bounded linear source operator

Original private PDELib R15 proofs by OpenAI Codex, 2026. The same two actual
infinite Green series define a bounded linear map from the original weighted
source space to continuous functions on the entire contained closed disk. This
is the high channel, not the full low-plus-high complement or a noncircular
Dirichlet inverse. Preserve inherited authorship and private research-use scope.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR15.HighLinear
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR9.LocalHighMode (coefficients coefficients_continuous coefficient_bound)
open PDELibNextR10 HighHalfSeries HighHalfCartesian
open PDELibNextR11.HighWeakTensor
open PDELibNextR14.PhysicalWeakGeometry

/-- An explicitly summable inverse-square high-channel majorant. -/
theorem majorant_summable : Summable (fun k : ℕ => 24/((k:ℝ)+2)^2) := by
  simpa only [show (12:ℝ)*2=24 by norm_num] using PDELibNextR9.HighModeSeries.summable_majorant (2:ℝ)

/-- The factor two accounts for both sine and cosine families. -/
def inverseConstant : ℝ := 2*(∑' k : ℕ, 24/((k:ℝ)+2)^2)

theorem inverseConstant_nonneg : 0≤ inverseConstant := by
  unfold inverseConstant
  exact mul_nonneg (by norm_num) (tsum_nonneg (fun k => by positivity))

/-- Uniform bound for each actual angular family on the complete cylinder. -/
theorem series_norm_bound (b : Bool) (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) (θ : ℝ) :
    ‖series T (coefficients D hδ ξ S hball (angularFamily b)) (angularFamily b) (t,θ)‖≤
      (∑' k : ℕ, 24/((k:ℝ)+2)^2)*‖S‖ := by
  have H := series_bound (by positivity : 0≤2*‖S‖)
    (coefficients_continuous D hδ ξ S hball
      (fun k => (angular_contDiff b ((k:ℝ)+2)).continuous))
    (fun k t ht => coefficient_bound D hδ ξ S hball hr ht (angularFamily b k)
      (fun θ _ => angular_bound b ((k:ℝ)+2) θ))
    (fun k θ => angular_bound b ((k:ℝ)+2) θ) (z:=(t,θ)) ht
  apply H.trans_eq
  calc
    _ = ∑' k : ℕ, (24/((k:ℝ)+2)^2)*‖S‖ := by apply tsum_congr;intro k;ring
    _ = _ := tsum_mul_right

theorem field_bound (b : Bool) (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {x : ℂ} (hx : x∈Metric.closedBall ξ (δ*Real.exp T)) :
    ‖field δ ξ T (coefficients D hδ ξ S hball (angularFamily b)) (angularFamily b) x‖≤
      (∑' k : ℕ, 24/((k:ℝ)+2)^2)*‖S‖ := by
  by_cases he : x=ξ
  · subst x
    rw [field_center,norm_zero]
    exact mul_nonneg (tsum_nonneg (fun k => by positivity)) (norm_nonneg _)
  · rw [field_off_center δ ξ T _ _ he]
    have ht := PDELibNextR12.PeriodicCartesian.coordinates_mapsTo hδ ξ
      ⟨hx,by simpa only [mem_singleton_iff] using he⟩
    exact series_norm_bound b D hδ ξ S hball hr ht _

theorem highField_bound (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {x : ℂ} (hx : x∈Metric.closedBall ξ (δ*Real.exp T)) :
    ‖highField D hδ ξ T S hball x‖≤ inverseConstant*‖S‖ := by
  unfold highField
  exact (norm_add_le _ _).trans ((add_le_add (field_bound true D hδ ξ S hball hr hx)
    (field_bound false D hδ ξ S hball hr hx)).trans_eq (by unfold inverseConstant;ring))

/-- The actual field including the already proved zero center extension. -/
def continuousField (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (S : WeightedSource.Space D) : C(Metric.closedBall ξ (δ*Real.exp T),ℝ) where
  toFun x := highField D hδ ξ T S hball x
  continuous_toFun := (PDELibNextR12.PeriodicCartesian.physical_both_continuousOn D hδ ξ S hball hr).domRestrict

/-- The same physical Green field depends linearly on the original source. -/
def linearField (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r) :
    WeightedSource.Space D →ₗ[ℝ] C(Metric.closedBall ξ (δ*Real.exp T),ℝ) where
  toFun := continuousField D hδ ξ hball hr
  map_add' S Q := by
    ext x
    change highField D hδ ξ T (S+Q) hball x=highField D hδ ξ T S hball x+highField D hδ ξ T Q hball x
    simpa only [one_smul,one_mul] using
      HighLinearSource.highField_superposition D hδ ξ S Q hball hr 1 1 x.property
  map_smul' a S := by
    ext x
    change highField D hδ ξ T (a • S) hball x=a*highField D hδ ξ T S hball x
    simpa only [zero_smul,add_zero,zero_mul] using
      HighLinearSource.highField_superposition D hδ ξ S (0:WeightedSource.Space D) hball hr a 0 x.property

theorem field_norm_bound (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (S : WeightedSource.Space D) :
    ‖continuousField D hδ ξ hball hr S‖≤ inverseConstant*‖S‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg inverseConstant_nonneg (norm_nonneg S))).mpr
  intro x
  exact highField_bound D hδ ξ S hball hr x.property

/-- A genuine bounded linear high-channel solver, not an assumed inverse. -/
def solutionOperator (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r) :
    WeightedSource.Space D →L[ℝ] C(Metric.closedBall ξ (δ*Real.exp T),ℝ) :=
  (linearField D hδ ξ hball hr).mkContinuous inverseConstant (field_norm_bound D hδ ξ hball hr)

@[simp] theorem solutionOperator_apply (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (S : WeightedSource.Space D) (x : Metric.closedBall ξ (δ*Real.exp T)) :
    solutionOperator D hδ ξ hball hr S x=highField D hδ ξ T S hball x := rfl

theorem solutionOperator_norm (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r) :
    ‖solutionOperator D hδ ξ hball hr‖≤ inverseConstant :=
  LinearMap.mkContinuous_norm_le _ inverseConstant_nonneg _

/-- Uniform source-difference stability on the whole closed physical disk. -/
theorem solutionOperator_stability (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (S Q : WeightedSource.Space D) :
    ‖solutionOperator D hδ ξ hball hr S-solutionOperator D hδ ξ hball hr Q‖≤
      inverseConstant*‖S-Q‖ := by
  rw [←map_sub]
  exact field_norm_bound D hδ ξ hball hr (S-Q)

/-- The actual high field has the proved zero center value. -/
theorem solutionOperator_center (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (S : WeightedSource.Space D) :
    solutionOperator D hδ ξ hball hr S
      ⟨ξ,Metric.mem_closedBall_self (by positivity : 0≤δ*Real.exp T)⟩=0 := by
  simp only [solutionOperator_apply,highField,field_center,add_zero]

/-- Exact outer Dirichlet trace of the same bounded linear solution map. -/
theorem solutionOperator_trace (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (S : WeightedSource.Space D) (x : Metric.closedBall ξ (δ*Real.exp T))
    (hx : ‖(x:ℂ)-ξ‖=δ*Real.exp T) : solutionOperator D hδ ξ hball hr S x=0 := by
  rw [solutionOperator_apply,highField,field_outer_trace hδ ξ _ _ hx,
    field_outer_trace hδ ξ _ _ hx,add_zero]

end PDELibNextR15.HighLinear
