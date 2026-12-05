import PDELibNextR14.Bubble.PhysicalWeakSource
import PDELibNextR14.Bubble.PeriodicWeak
import PDELibNextR14.Bubble.PhysicalSourceCenter

/-!
# Actual Cartesian high-mode weak PDE on the punctured contained disk

Original private PDELib R14 proofs by OpenAI Codex, 2026. The actual Green
series, original-domain high source, normalized bubble potential, Cartesian
Laplacian, and plane-volume measure occur in one equation. Periodic cutoff
errors cancel by proof; source extension choices are eliminated by proof.
This establishes the punctured-disk high-mode equation only. It does not claim
weak removal of the center, low-mode completion, or a general-domain inverse.
Retain all inherited author/source notices and personal research use scope.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR14.PhysicalWeak
open PDELibNextR14.PhysicalWeakGeometry PDELibNextR14.PhysicalWeakArea
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource

/-- The same actual high-mode Green field solves the Cartesian weak PDE
against every C² compact physical test in the punctured contained disk. -/
theorem physical_high_weak (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) (hξ : ξ∉tsupport f)
    (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    (∫x : ℂ, highField D hδ ξ T S hball x*
      (Laplacian.laplacian f x+
        Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)*f x))=
    (∫x : ℂ, cartesianSource δ ξ (physicalData D (δ^2) ξ S) x*f x) := by
  have hclosed := hfdisk.trans Metric.ball_subset_closedBall
  change (∫x : ℂ, highField D hδ ξ T S hball x*adjoint δ ξ f x)=_
  rw [inverse_area_tfirst D hδ ξ S hball hr hf hs hξ hfdisk,
    PhysicalWeakSource.physical_source_area D hδ ξ S hball hr hf.continuous hs hξ hclosed]
  exact PeriodicWeak.physical_high_period D hδ ξ S hball hr hf hs hξ hclosed

/-- Genuine integrability accompanies the actual PDE identity on both sides;
there is no use of a default value for a divergent Bochner integral. -/
theorem physical_high_weak_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) (hξ : ξ∉tsupport f)
    (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    Integrable (fun x : ℂ => highField D hδ ξ T S hball x*
      (Laplacian.laplacian f x+
        Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)*f x)) ∧
    Integrable (fun x : ℂ => cartesianSource δ ξ (physicalData D (δ^2) ξ S) x*f x) :=
  ⟨inverse_integrable D hδ ξ S hball hr hf hs hfdisk,
   PhysicalWeakSource.physical_source_integrable D hδ ξ S hball hr hf.continuous hs hξ
    (hfdisk.trans Metric.ball_subset_closedBall)⟩

/-- The same punctured-disk weak PDE with the genuinely continuous completed
high source. This does not remove the center from the test-support condition. -/
theorem physical_high_weak_completed (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) (hξ : ξ∉tsupport f)
    (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    (∫x : ℂ, highField D hδ ξ T S hball x*
      (Laplacian.laplacian f x+
        Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)*f x))=
    (∫x : ℂ, PhysicalSourceCenter.source δ ξ (physicalData D (δ^2) ξ S) x*f x) := by
  rw [physical_high_weak D hδ ξ S hball hr hf hs hξ hfdisk]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x=ξ
  · subst x
    simp only [image_eq_zero_of_notMem_tsupport hξ,mul_zero]
  · rw [PhysicalSourceCenter.source_off_center δ ξ _ hx]

end PDELibNextR14.PhysicalWeak
