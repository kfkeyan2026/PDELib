import PDELibNextR16.Bubble.TranslationLinear
import PDELibNextR14.Bubble.ScaleLinear
import PDELibNextR15.Bubble.HighLinear

/-!+# The actual assembled local field as a uniformly bounded source operator

Original private PDELib R16 implementation by OpenAI Codex. The three summands
are the already constructed scale, two-translation and infinite high-mode
Green fields. This is a local whole-bubble operator on a contained disk; it is
not an assertion of a general noncircular-domain complement inverse.
Inherited authorship and private research-use scope remain applicable.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR16.FullLinear
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 WeightedSource
open PDELibNextR13 ScaleResolvent ScaleUniform

/-- The actual three previously constructed fields, with no new abstract solution. -/
def fullField (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (x : ℂ) : ℝ :=
  PDELibNextR13.ScaleCartesian.field δ ξ T (PDELibNextR12.ScaleDomain.meanData D hδ ξ S hball) x+
    TranslationCartesian.physicalField D hδ ξ S hball T x+
    PDELibNextR14.PhysicalWeakGeometry.highField D hδ ξ T S hball x

def inverseConstant : ℝ := 5*ScaleUniform.inverseConstant+
  4*PDELibNextR11.TranslationPhysical.physicalConstant+PDELibNextR15.HighLinear.inverseConstant

theorem inverseConstant_nonneg : 0≤ inverseConstant := by
  have h₀ := ScaleUniform.inverseConstant_pos
  have h₁ := PDELibNextR11.TranslationPhysical.physicalConstant_pos
  have h₂ := PDELibNextR15.HighLinear.inverseConstant_nonneg
  unfold inverseConstant
  positivity

theorem translation_threshold {T : ℝ} (hT : threshold≤T) : 1≤T := by
  linarith [threshold_ge_eight]

/-- Sum of the genuine bounded linear channel maps on the original source. -/
def solutionOperator (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : threshold≤T) :
    WeightedSource.Space D →L[ℝ] C(Metric.closedBall ξ (δ*Real.exp T),ℝ) :=
  PDELibNextR14.ScaleLinear.solutionOperator D hδ ξ hball hr hT+
    TranslationLinear.solutionOperator D hδ ξ hball hr (translation_threshold hT)+
    PDELibNextR15.HighLinear.solutionOperator D hδ ξ hball hr

@[simp] theorem solutionOperator_apply (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : threshold≤T) (S : WeightedSource.Space D)
    (x : Metric.closedBall ξ (δ*Real.exp T)) :
    solutionOperator D hδ ξ hball hr hT S x=fullField D hδ ξ T S hball x := rfl

theorem solutionOperator_norm (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : threshold≤T) : ‖solutionOperator D hδ ξ hball hr hT‖≤ inverseConstant := by
  apply ContinuousLinearMap.opNorm_le_bound _ inverseConstant_nonneg
  intro S
  apply (ContinuousMap.norm_le _ (mul_nonneg inverseConstant_nonneg (norm_nonneg S))).mpr
  intro x
  rw [solutionOperator_apply,fullField]
  have hs := PDELibNextR13.ScaleCartesian.physical_bound D hδ ξ S hball hr hT x.property
  have ht := TranslationCartesian.physical_bound D hδ ξ S hball hr (translation_threshold hT) x.property
  have hh := PDELibNextR15.HighLinear.highField_bound D hδ ξ S hball hr x.property
  rw [←Real.norm_eq_abs] at hs ht
  have H₀ := norm_add_le
    (PDELibNextR13.ScaleCartesian.field δ ξ T (PDELibNextR12.ScaleDomain.meanData D hδ ξ S hball) x)
    (TranslationCartesian.physicalField D hδ ξ S hball T x)
  have H₁ := norm_add_le
    (PDELibNextR13.ScaleCartesian.field δ ξ T (PDELibNextR12.ScaleDomain.meanData D hδ ξ S hball) x+
      TranslationCartesian.physicalField D hδ ξ S hball T x)
    (PDELibNextR14.PhysicalWeakGeometry.highField D hδ ξ T S hball x)
  have E : 5*ScaleUniform.inverseConstant*‖S‖+
      4*PDELibNextR11.TranslationPhysical.physicalConstant*‖S‖+
      PDELibNextR15.HighLinear.inverseConstant*‖S‖=inverseConstant*‖S‖ := by
    unfold inverseConstant
    ring
  exact H₁.trans ((add_le_add (H₀.trans (add_le_add hs ht)) hh).trans_eq E)

theorem solutionOperator_stability (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : threshold≤T) (S Q : WeightedSource.Space D) :
    ‖solutionOperator D hδ ξ hball hr hT S-solutionOperator D hδ ξ hball hr hT Q‖≤
      inverseConstant*‖S-Q‖ := by
  rw [←map_sub]
  exact ((solutionOperator D hδ ξ hball hr hT).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (solutionOperator_norm D hδ ξ hball hr hT) (norm_nonneg _))

theorem fullField_continuousOn (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) :
    ContinuousOn (fullField D hδ ξ T S hball) (Metric.closedBall ξ (δ*Real.exp T)) :=
  ((PDELibNextR13.ScaleCartesian.physical_continuousOn_closedBall D hδ ξ S hball hr).add
    (TranslationCartesian.physical_continuous D hδ ξ S hball hr).continuousOn).add
    (PDELibNextR12.PeriodicCartesian.physical_both_continuousOn D hδ ξ S hball hr)

/-- The true scale center value survives the assembled field; it is not set to zero. -/
theorem fullField_center (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) :
    fullField D hδ ξ T S hball ξ=
      PDELibNextR13.ScaleOrthogonal.innerValue T (PDELibNextR12.ScaleDomain.meanData D hδ ξ S hball) := by
  simp [fullField,PDELibNextR13.ScaleCartesian.field_center,
    TranslationCartesian.physicalField,TranslationCartesian.field_center,
    PDELibNextR14.PhysicalWeakGeometry.highField,PDELibNextR10.HighHalfCartesian.field_center]

theorem solutionOperator_trace (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : Metric.closedBall ξ r ⊆ D.region) (hr : δ*Real.exp T≤r)
    (hT : threshold≤T) (S : WeightedSource.Space D)
    (x : Metric.closedBall ξ (δ*Real.exp T)) (hx : ‖(x:ℂ)-ξ‖=δ*Real.exp T) :
    solutionOperator D hδ ξ hball hr hT S x=0 := by
  change PDELibNextR14.ScaleLinear.solutionOperator D hδ ξ hball hr hT S x+
    TranslationLinear.solutionOperator D hδ ξ hball hr (translation_threshold hT) S x+
    PDELibNextR15.HighLinear.solutionOperator D hδ ξ hball hr S x=0
  rw [PDELibNextR14.ScaleLinear.solutionOperator_trace D hδ ξ hball hr hT S x hx,
    TranslationLinear.solutionOperator_trace D hδ ξ hball hr (translation_threshold hT) S x hx,
    PDELibNextR15.HighLinear.solutionOperator_trace D hδ ξ hball hr S x hx]
  norm_num

end PDELibNextR16.FullLinear
