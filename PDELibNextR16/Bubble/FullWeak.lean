import PDELibNextR16.Bubble.FullLinear
import PDELibNextR16.Bubble.ScaleWeak
import PDELibNextR16.Bubble.TranslationWeak
import PDELibNextR15.Bubble.PhysicalWeakCenter

/-!+# The actual assembled local augmented PDE with the original full source

Original private PDELib R16 proofs by OpenAI Codex. Actual mean, first and
infinite high modes reconstruct the original weighted physical source up to
the three explicitly constructed annular corrections. All volume pairings
are proved integrable and tests may contain the center. The potential remains
the whole bubble; a general-domain projected-bubble inverse is not asserted.
Preserve inherited authorship and personal research-use restrictions.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR16.FullWeak
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 WeightedSource LocalFourierSource
open PDELibNextR14 PhysicalWeakGeometry
open FullLinear

/-- The original full physical source with exactly the three actual multipliers. -/
def correctedSource (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (x : ℂ) : ℝ :=
  physicalData D (δ^2) ξ S x-
    PDELibNextR13.ScaleDomain.multiplier D hδ ξ S hball T*ScaleWeakData.correctionSource δ ξ x-
    PDELibNextR11.TranslationDomain.multiplier D hδ ξ S hball T Real.cos*
      TranslationWeakProfile.corrector true δ ξ x-
    PDELibNextR11.TranslationDomain.multiplier D hδ ξ S hball T Real.sin*
      TranslationWeakProfile.corrector false δ ξ x

@[simp] theorem correctedSource_center (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) :
    correctedSource D hδ ξ T S hball ξ=physicalData D (δ^2) ξ S ξ := by
  simp [correctedSource]

/-- Exact reconstruction is volume-AE; it does not conflate the old high source's
totalized center value with its continuous completion. -/
theorem source_sum_ae (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) :
    (fun x => ScaleWeakSource.physicalSource D hδ ξ S hball T x+
      TranslationWeak.totalSource D hδ ξ S hball T x+
      cartesianSource δ ξ (physicalData D (δ^2) ξ S) x)=ᵐ[volume]
      correctedSource D hδ ξ T S hball := by
  filter_upwards [FullSource.reconstruct_ae hδ ξ (physicalData D (δ^2) ξ S)] with x hx
  dsimp only [ScaleWeakSource.physicalSource,ScaleWeakData.source,
    TranslationWeak.totalSource,TranslationWeakSource.physicalSource,FullSource.trig,
    correctedSource,Bool.false_eq_true,↓reduceIte]
  simp only [Bool.false_eq_true,↓reduceIte]
  linear_combination hx

/-- All local modes satisfy the actual augmented PDE for the same original full
source. No desired inverse or weak equation is supplied as a hypothesis. -/
theorem physical_weak_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    Integrable (fun x : ℂ => fullField D hδ ξ T S hball x*adjoint δ ξ f x) ∧
    Integrable (fun x : ℂ => correctedSource D hδ ξ T S hball x*f x) ∧
    (∫x : ℂ,fullField D hδ ξ T S hball x*adjoint δ ξ f x)=
      ∫x : ℂ,correctedSource D hδ ξ T S hball x*f x := by
  obtain ⟨hi₀,hg₀⟩ := ScaleWeak.physical_scale_weak_integrable D hδ ξ S hball hr hf hs hfdisk
  have he₀ := ScaleWeak.physical_scale_weak D hδ ξ S hball hr hf hs hfdisk
  obtain ⟨hi₁,hg₁,he₁⟩ := TranslationWeak.physical_weak_integrable D hδ ξ S hball hr hf hs hfdisk
  obtain ⟨hi₂,hg₂⟩ := PDELibNextR15.PhysicalWeakCenter.physical_high_weak_integrable
    D hδ ξ S hball hr hf hs hfdisk
  have he₂ := PDELibNextR15.PhysicalWeakCenter.physical_high_weak D hδ ξ S hball hr hf hs hfdisk
  let a₀ := fun x : ℂ => PDELibNextR13.ScaleCartesian.field δ ξ T
    (PDELibNextR12.ScaleDomain.meanData D hδ ξ S hball) x*adjoint δ ξ f x
  let a₁ := fun x : ℂ => TranslationCartesian.physicalField D hδ ξ S hball T x*adjoint δ ξ f x
  let a₂ := fun x : ℂ => highField D hδ ξ T S hball x*adjoint δ ξ f x
  let g₀ := fun x : ℂ => ScaleWeakSource.physicalSource D hδ ξ S hball T x*f x
  let g₁ := fun x : ℂ => TranslationWeak.totalSource D hδ ξ S hball T x*f x
  let g₂ := fun x : ℂ => cartesianSource δ ξ (physicalData D (δ^2) ξ S) x*f x
  change Integrable a₀ at hi₀
  change Integrable a₁ at hi₁
  change Integrable a₂ at hi₂
  change Integrable g₀ at hg₀
  change Integrable g₁ at hg₁
  change Integrable g₂ at hg₂
  have A : (fun x : ℂ => fullField D hδ ξ T S hball x*adjoint δ ξ f x)=a₀+a₁+a₂ := by
    funext x
    dsimp only [fullField,a₀,a₁,a₂,Pi.add_apply]
    ring
  have B : g₀+g₁+g₂=ᵐ[volume] (fun x => correctedSource D hδ ξ T S hball x*f x) := by
    filter_upwards [source_sum_ae D hδ ξ T S hball] with x hx
    dsimp only [g₀,g₁,g₂,Pi.add_apply]
    linear_combination f x*hx
  have J : Integrable (g₀+g₁+g₂) := (hg₀.add hg₁).add hg₂
  refine ⟨?_,J.congr B,?_⟩
  · rw [A]
    exact (hi₀.add hi₁).add hi₂
  · rw [A]
    change (∫x : ℂ,(a₀+a₁) x+a₂ x)=_
    rw [integral_add (hi₀.add hi₁) hi₂]
    change (∫x : ℂ,a₀ x+a₁ x)+(∫x : ℂ,a₂ x)=_
    rw [integral_add hi₀ hi₁]
    change (∫x,a₀ x)+(∫x,a₁ x)+(∫x,a₂ x)=_
    change (∫x,a₀ x)=∫x,g₀ x at he₀
    change (∫x,a₁ x)=∫x,g₁ x at he₁
    change (∫x,a₂ x)=∫x,g₂ x at he₂
    rw [he₀,he₁,he₂,←integral_add hg₀ hg₁]
    change (∫x : ℂ,(g₀+g₁) x)+(∫x : ℂ,g₂ x)=_
    rw [←integral_add (hg₀.add hg₁) hg₂]
    exact integral_congr_ae B

theorem physical_weak (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    (∫x : ℂ,fullField D hδ ξ T S hball x*adjoint δ ξ f x)=
      ∫x : ℂ,correctedSource D hδ ξ T S hball x*f x :=
  (physical_weak_integrable D hδ ξ S hball hr hf hs hfdisk).2.2

end PDELibNextR16.FullWeak
