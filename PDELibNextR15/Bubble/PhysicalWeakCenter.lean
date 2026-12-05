import PDELibNextR15.Bubble.PhysicalCenterData
import PDELibNextR15.Bubble.WeakRemovable

/-!
# Actual high-mode weak PDE through the bubble center

Original private PDELib R15 proofs by OpenAI Codex, 2026. The proved center
removability theorem is applied to the same original Green high field and the
same original physical source. Compact C² tests may contain the center in their
support. The equation is on the contained open disk; this is not an all-mode or
noncircular-domain inverse. All inherited author and private-use notices apply.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR15.PhysicalWeakCenter
open PDELibNextR14 PhysicalWeakGeometry PhysicalSourceCenter
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource

/-- The actual physical weak equation with the continuous source completion,
now for every compact C² test in the contained open disk, including the center. -/
theorem physical_high_weak_completed (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f)
    (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    (∫x : ℂ, highField D hδ ξ T S hball x*
      (Laplacian.laplacian f x+
        Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)*f x))=
    (∫x : ℂ, source δ ξ (physicalData D (δ^2) ξ S) x*f x) := by
  have hpot : Continuous (fun x : ℂ =>
      Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)) :=
    Real.continuous_exp.comp
      (PDELibNextR7.MovingProjection.wholeBubble_continuous (sq_pos_of_pos hδ) ξ)
  apply WeakRemovable.weak_eq Metric.isOpen_ball
    (Metric.mem_ball_self (mul_pos hδ (Real.exp_pos T)))
    (PhysicalCenterData.highField_continuousOn D hδ ξ S hball hr)
    hpot.continuousOn
    (PhysicalCenterData.source_continuousOn D hδ ξ S hball hr)
    (PhysicalCenterData.highField_center D hδ ξ T S hball)
    (fun k hk hks hkd hkξ =>
      PDELibNextR14.PhysicalWeak.physical_high_weak_completed D hδ ξ S hball hr
        hk hks hkξ hkd) hf hs hfdisk

/-- The same full-disk weak equation expressed with the original physical high
source; its original center value is identified by an actual volume-AE proof. -/
theorem physical_high_weak (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f)
    (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    (∫x : ℂ, highField D hδ ξ T S hball x*
      (Laplacian.laplacian f x+
        Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)*f x))=
    (∫x : ℂ, cartesianSource δ ξ (physicalData D (δ^2) ξ S) x*f x) := by
  rw [physical_high_weak_completed D hδ ξ S hball hr hf hs hfdisk]
  exact PhysicalCenterData.source_pairing_eq δ ξ (physicalData D (δ^2) ξ S) f

/-- Genuine integrability accompanies the full-disk original-source identity,
without any excluded-center support condition. -/
theorem physical_high_weak_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f)
    (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    Integrable (fun x : ℂ => highField D hδ ξ T S hball x*
      (Laplacian.laplacian f x+
        Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)*f x)) ∧
    Integrable (fun x : ℂ => cartesianSource δ ξ (physicalData D (δ^2) ξ S) x*f x) :=
  PhysicalCenterData.pairings_integrable D hδ ξ S hball hr hf hs hfdisk

end PDELibNextR15.PhysicalWeakCenter
