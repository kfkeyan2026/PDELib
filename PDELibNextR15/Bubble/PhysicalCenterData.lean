import PDELibNextR14.Bubble.PhysicalWeak

/-!
# Actual data for removal of the physical high-mode center

Original private PDELib R15 proofs by OpenAI Codex, 2026. The old source and
its continuously completed representative are explicitly identified almost
everywhere in actual plane volume. Both physical pairings are integrable even
when the test support contains the center. This alone is not the removable
weak-PDE theorem. Inherited authorship and private research scope are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR15.PhysicalCenterData
open PDELibNextR14 PhysicalWeakGeometry PhysicalSourceCenter
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource

/-- The continuous center completion changes only one volume-null point. -/
theorem source_ae (δ : ℝ) (ξ : ℂ) (F : ℂ → ℝ) :
    source δ ξ F =ᵐ[volume] cartesianSource δ ξ F := by
  filter_upwards [volume.ae_ne ξ] with x hx
  exact source_off_center δ ξ F hx

/-- Actual test pairings agree, including tests which are nonzero at ξ. -/
theorem source_pairing_ae (δ : ℝ) (ξ : ℂ) (F f : ℂ → ℝ) :
    (fun x => source δ ξ F x*f x) =ᵐ[volume]
      (fun x => cartesianSource δ ξ F x*f x) := by
  filter_upwards [source_ae δ ξ F] with x hx
  rw [hx]

theorem source_pairing_eq (δ : ℝ) (ξ : ℂ) (F f : ℂ → ℝ) :
    (∫ x : ℂ, source δ ξ F x*f x)=∫ x : ℂ, cartesianSource δ ξ F x*f x :=
  integral_congr_ae (source_pairing_ae δ ξ F f)

/-- The actual Green high field has its already constructed zero center value. -/
theorem highField_center (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) :
    highField D hδ ξ T S hball ξ=0 := by
  simp only [highField,PDELibNextR10.HighHalfCartesian.field_center,add_zero]

/-- The same actual Green field is continuous on the entire physical open disk. -/
theorem highField_continuousOn (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) :
    ContinuousOn (highField D hδ ξ T S hball) (Metric.ball ξ (δ*Real.exp T)) :=
  (PDELibNextR12.PeriodicCartesian.physical_both_continuousOn D hδ ξ S hball hr).mono
    Metric.ball_subset_closedBall

/-- The genuinely completed original physical high source is continuous on the
same open disk, without a fictitious global continuity assumption. -/
theorem source_continuousOn (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) :
    ContinuousOn (source δ ξ (physicalData D (δ^2) ξ S))
      (Metric.ball ξ (δ*Real.exp T)) :=
  (physical_source_continuousOn D hδ ξ S hball hr).mono Metric.ball_subset_closedBall

/-- Both original physical volume pairings are genuinely integrable for tests
whose support may include the center. No weak PDE conclusion is used. -/
theorem pairings_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f)
    (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    Integrable (fun x : ℂ => highField D hδ ξ T S hball x*
      (Laplacian.laplacian f x+
        Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)*f x)) ∧
    Integrable (fun x : ℂ => cartesianSource δ ξ (physicalData D (δ^2) ξ S) x*f x) := by
  refine ⟨PhysicalWeakArea.inverse_integrable D hδ ξ S hball hr hf hs hfdisk,?_⟩
  exact (physical_density_integrable D hδ ξ S hball hr hf.continuous hs
    (hfdisk.trans Metric.ball_subset_closedBall)).congr
      (source_pairing_ae δ ξ (physicalData D (δ^2) ξ S) f)

end PDELibNextR15.PhysicalCenterData
