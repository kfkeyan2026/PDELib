import PDELibNextR16.Bubble.TranslationAlgebra
import PDELibNextR16.Bubble.TranslationCartesian
import PDELibNextR15.Bubble.HighLinearSource

/-!
# Actual translation solution and multipliers as bounded linear source maps

Private PDELib R16 proofs by OpenAI Codex. All source identities are proved on
contained circles; no global linearity of a chosen Tietze extension is assumed.
The same solution-orthogonal radial inverses define the continuous physical
field, with original weighted source, uniform bound and actual circular trace.
Inherited authorship and personal research-use restrictions are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR16.TranslationLinear
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR11 TranslationDomain TranslationPhysical
open TranslationCartesian

/-- The actual angular source preserves superposition only where it is used. -/
theorem data_superposition (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S Q : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) (a b : ℝ) {k : ℝ → ℝ} (hk : Continuous k) :
    data D hδ ξ (a • S+b • Q) hball k t=
      a*data D hδ ξ S hball k t+b*data D hδ ξ Q hball k t :=
  PDELibNextR15.HighLinearSource.angular_superposition D hδ ξ S Q hball hr ht a b hk

theorem solution_superposition (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S Q : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : 1≤T) (ht : t≤T) (a b : ℝ)
    {k : ℝ → ℝ} (hk : Continuous k) (hk1 : ∀θ∈Icc (0:ℝ) (2*Real.pi), |k θ|≤1) :
    solution D hδ ξ (a • S+b • Q) hball T k t=
      a*solution D hδ ξ S hball T k t+b*solution D hδ ξ Q hball T k t :=
  TranslationAlgebra.projected_superposition hT ht
    (fun _s hs => data_superposition D hδ ξ S Q hball hr hs a b hk)
    (data_continuous D hδ ξ S hball hk) (data_continuous D hδ ξ Q hball hk)
    (LocalFourierSource.angular_integrable D hδ ξ S hball hr hk hk1)
    (LocalFourierSource.angular_integrable D hδ ξ Q hball hr hk hk1)

theorem multiplier_superposition (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S Q : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : 1≤T) (a b : ℝ)
    {k : ℝ → ℝ} (hk : Continuous k) (hk1 : ∀θ∈Icc (0:ℝ) (2*Real.pi), |k θ|≤1) :
    multiplier D hδ ξ (a • S+b • Q) hball T k=
      a*multiplier D hδ ξ S hball T k+b*multiplier D hδ ξ Q hball T k :=
  TranslationAlgebra.coefficient_superposition hT
    (fun _s hs => data_superposition D hδ ξ S Q hball hr hs a b hk)
    (data_continuous D hδ ξ S hball hk) (data_continuous D hδ ξ Q hball hk)
    (LocalFourierSource.angular_integrable D hδ ξ S hball hr hk hk1)
    (LocalFourierSource.angular_integrable D hδ ξ Q hball hr hk hk1)

/-- Superposition of the actual two-direction Cartesian field, including center. -/
theorem field_superposition (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S Q : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : 1≤T) (a b : ℝ) {x : ℂ}
    (hx : x∈Metric.closedBall ξ (δ*Real.exp T)) :
    physicalField D hδ ξ (a • S+b • Q) hball T x=
      a*physicalField D hδ ξ S hball T x+b*physicalField D hδ ξ Q hball T x := by
  by_cases he : x=ξ
  · subst x;simp only [physicalField,field_center,mul_zero,add_zero]
  · have hp : 0<‖x-ξ‖/δ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) hδ
    have H : ‖x-ξ‖≤δ*Real.exp T := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
    have ht : Real.log (‖x-ξ‖/δ)≤T :=
      (Real.log_le_iff_le_exp hp).mpr ((div_le_iff₀ hδ).mpr (by simpa only [mul_comm] using H))
    simp only [physicalField,field,component]
    rw [solution_superposition D hδ ξ S Q hball hr hT ht a b Real.continuous_cos
      (fun θ _ => Real.abs_cos_le_one θ),
      solution_superposition D hδ ξ S Q hball hr hT ht a b Real.continuous_sin
      (fun θ _ => Real.abs_sin_le_one θ)]
    ring

/-- The same actual physical translation field on the complete closed disk. -/
def continuousField (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (S : WeightedSource.Space D) : C(Metric.closedBall ξ (δ*Real.exp T),ℝ) where
  toFun x := physicalField D hδ ξ S hball T x
  continuous_toFun := (physical_continuous D hδ ξ S hball hr).comp continuous_subtype_val

def linearField (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r) (hT : 1≤T) :
    WeightedSource.Space D →ₗ[ℝ] C(Metric.closedBall ξ (δ*Real.exp T),ℝ) where
  toFun := continuousField D hδ ξ hball hr
  map_add' S Q := by
    ext x
    change physicalField D hδ ξ (S+Q) hball T x=
      physicalField D hδ ξ S hball T x+physicalField D hδ ξ Q hball T x
    simpa only [one_smul,one_mul] using field_superposition D hδ ξ S Q hball hr hT 1 1 x.property
  map_smul' a S := by
    ext x
    change physicalField D hδ ξ (a • S) hball T x=a*physicalField D hδ ξ S hball T x
    simpa only [zero_smul,add_zero,zero_mul] using
      field_superposition D hδ ξ S (0:WeightedSource.Space D) hball hr hT a 0 x.property

theorem field_norm_bound (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : 1≤T) (S : WeightedSource.Space D) :
    ‖continuousField D hδ ξ hball hr S‖≤(4*physicalConstant)*‖S‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg (by norm_num) physicalConstant_pos.le) (norm_nonneg S))).mpr
  intro x
  exact physical_bound D hδ ξ S hball hr hT x.property

def solutionOperator (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r) (hT : 1≤T) :
    WeightedSource.Space D →L[ℝ] C(Metric.closedBall ξ (δ*Real.exp T),ℝ) :=
  (linearField D hδ ξ hball hr hT).mkContinuous (4*physicalConstant)
    (field_norm_bound D hδ ξ hball hr hT)

@[simp] theorem solutionOperator_apply (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : 1≤T) (S : WeightedSource.Space D) (x : Metric.closedBall ξ (δ*Real.exp T)) :
    solutionOperator D hδ ξ hball hr hT S x=physicalField D hδ ξ S hball T x := rfl

theorem solutionOperator_norm (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r) (hT : 1≤T) :
    ‖solutionOperator D hδ ξ hball hr hT‖≤4*physicalConstant :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (by norm_num) physicalConstant_pos.le) _

def linearMultiplier (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r) (hT : 1≤T)
    {k : ℝ → ℝ} (hk : Continuous k) (hk1 : ∀θ∈Icc (0:ℝ) (2*Real.pi), |k θ|≤1) :
    WeightedSource.Space D →ₗ[ℝ] ℝ where
  toFun S := multiplier D hδ ξ S hball T k
  map_add' S Q := by
    simpa only [one_smul,one_mul] using multiplier_superposition D hδ ξ S Q hball hr hT 1 1 hk hk1
  map_smul' a S := by
    simpa only [zero_smul,add_zero,zero_mul,smul_eq_mul,RingHom.id_apply] using
      multiplier_superposition D hδ ξ S (0:WeightedSource.Space D) hball hr hT a 0 hk hk1

/-- Genuine source-to-augmentation multiplier; specialize k to cos or sin. -/
def multiplierOperator (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r) (hT : 1≤T)
    {k : ℝ → ℝ} (hk : Continuous k) (hk1 : ∀θ∈Icc (0:ℝ) (2*Real.pi), |k θ|≤1) :
    WeightedSource.Space D →L[ℝ] ℝ :=
  (linearMultiplier D hδ ξ hball hr hT hk hk1).mkContinuous
    (4*PDELibNextR10.OrthogonalUniform.responseConstant)
    (fun S => multiplier_bound D hδ ξ S hball hr hT hk hk1)

@[simp] theorem multiplierOperator_apply (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r) (hT : 1≤T)
    {k : ℝ → ℝ} (hk : Continuous k) (hk1 : ∀θ∈Icc (0:ℝ) (2*Real.pi), |k θ|≤1)
    (S : WeightedSource.Space D) :
    multiplierOperator D hδ ξ hball hr hT hk hk1 S=multiplier D hδ ξ S hball T k := rfl

theorem multiplierOperator_norm (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r) (hT : 1≤T)
    {k : ℝ → ℝ} (hk : Continuous k) (hk1 : ∀θ∈Icc (0:ℝ) (2*Real.pi), |k θ|≤1) :
    ‖multiplierOperator D hδ ξ hball hr hT hk hk1‖≤4*PDELibNextR10.OrthogonalUniform.responseConstant :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (by norm_num) PDELibNextR10.OrthogonalUniform.responseConstant_pos.le) _

theorem solutionOperator_stability (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : 1≤T) (S Q : WeightedSource.Space D) :
    ‖solutionOperator D hδ ξ hball hr hT S-solutionOperator D hδ ξ hball hr hT Q‖≤
      (4*physicalConstant)*‖S-Q‖ := by
  rw [←map_sub]
  exact field_norm_bound D hδ ξ hball hr hT (S-Q)

@[simp] theorem solutionOperator_center (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : 1≤T) (S : WeightedSource.Space D) :
    solutionOperator D hδ ξ hball hr hT S
      ⟨ξ,Metric.mem_closedBall_self (by positivity : 0≤δ*Real.exp T)⟩=0 := by
  simp only [solutionOperator_apply,physicalField,field_center]

theorem solutionOperator_trace (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : 1≤T) (S : WeightedSource.Space D) (x : Metric.closedBall ξ (δ*Real.exp T))
    (hx : ‖(x:ℂ)-ξ‖=δ*Real.exp T) : solutionOperator D hδ ξ hball hr hT S x=0 :=
  physical_trace D hδ ξ S hball hx

/-- The actual physical field has genuinely integrable translation moments. -/
theorem physical_moment_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (a : ℂ) :
    Integrable (fun x : ℂ => PDELibNextR10.PhysicalOrthogonality.cutoffWeight δ (x-ξ)*
      PDELibNextR11.PhysicalTranslations.dipole δ PDELibNextR7.TranslationGreen.w a (x-ξ)*
      physicalField D hδ ξ S hball T x) := by
  simp_rw [physicalField,field_eq_existing]
  change Integrable (fun x : ℂ => PDELibNextR11.PhysicalTranslations.fieldDensity δ
    (solution D hδ ξ S hball T Real.cos) (solution D hδ ξ S hball T Real.sin) a (x-ξ))
  have H := PDELibNextR11.PhysicalTranslations.fieldDensity_integrable hδ
    (PDELibNextR9.OrthogonalInverse.projected_continuous T
      (data_continuous D hδ ξ S hball Real.continuous_cos))
    (PDELibNextR9.OrthogonalInverse.projected_continuous T
      (data_continuous D hδ ξ S hball Real.continuous_sin)) a
  simpa only [solution,sub_eq_add_neg] using H.comp_add_right (-ξ)

/-- Both actual translation moments vanish, hence so does every planar direction. -/
theorem physical_area_orthogonal (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hT : 1≤T) (a : ℂ) :
    (∫x : ℂ, PDELibNextR10.PhysicalOrthogonality.cutoffWeight δ (x-ξ)*
      PDELibNextR11.PhysicalTranslations.dipole δ PDELibNextR7.TranslationGreen.w a (x-ξ)*
      physicalField D hδ ξ S hball T x)=0 := by
  simp_rw [physicalField,field_eq_existing]
  exact PDELibNextR11.PhysicalTranslations.projected_field_area_zero hδ hT
    (data_continuous D hδ ξ S hball Real.continuous_cos)
    (data_continuous D hδ ξ S hball Real.continuous_sin) ξ a

end PDELibNextR16.TranslationLinear
