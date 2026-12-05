import PDELibNextR16.Bubble.ScaleWeakSource
import PDELibNextR16.Bubble.LowWeakPhysical
import PDELibNextR15.Bubble.WeakRemovableGeneral

/-!
# Actual solution-orthogonal scale response as a full-disk weak PDE

Original private PDELib R16 proofs by OpenAI Codex, 2026. The constructed R13
radial response is transported through the proved cylindrical weak/area bridge.
Its genuine finite center value is retained; the arbitrary-center removability
theorem proves the weak identity on tests that may contain the center. The RHS
is the actual original-domain angular mean minus the constructed compact scale
multiplier. This is one local channel, not a full noncircular-domain inverse.
Preserve all inherited source/authorship notices and personal research scope.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR16.ScaleWeak
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR13 ScaleOrthogonal ScaleCartesian
open PDELibNextR12.ScaleDomain (meanData mean_continuous)
open PDELibNextR16 ScaleWeakData ScaleWeakSource
open PDELibNextR11.HighWeakTensor (angular)

/-- The same genuine scale field satisfies the actual Cartesian equation
against all compact C² physical tests away from the center. -/
theorem physical_scale_weak_off_center (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) (hξ : ξ∉tsupport f)
    (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    (∫x : ℂ, ScaleCartesian.field δ ξ T (meanData D hδ ξ S hball) x*
      (Laplacian.laplacian f x+
        Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)*f x))=
    (∫x : ℂ, physicalSource D hδ ξ S hball T x*f x) := by
  let g := meanData D hδ ξ S hball
  let c := PDELibNextR13.ScaleDomain.multiplier D hδ ξ S hball T
  have hg : Continuous g := mean_continuous D hδ ξ S hball
  have hq : Continuous (fun t => g t-c*PDELibNextR12.ScaleSource.source t) :=
    hg.sub (continuous_const.mul PDELibNextR12.ScaleSource.source_continuous)
  have he (t : ℝ) : deriv (deriv (ScaleOrthogonal.solution T g)) t+
      (2*PDELibBubble.Jacobi.p t-(0:ℝ)^2)*ScaleOrthogonal.solution T g t=
      g t-c*PDELibNextR12.ScaleSource.source t := by
    simpa [c,PDELibNextR13.ScaleDomain.multiplier] using ScaleOrthogonal.solution_equation T t hg
  have hu := ScaleCartesian.field_continuous hδ ξ hg
    (PDELibNextR13.ScaleDomain.mean_integrable D hδ ξ S hball hr)
  have hG := (physicalSource_continuousOn D hδ ξ S hball hr).mono
    Metric.ball_subset_closedBall
  change (∫x : ℂ, ScaleCartesian.field δ ξ T g x*
    PDELibNextR14.PhysicalWeakGeometry.adjoint δ ξ f x)=_
  exact LowWeakPhysical.off_center hδ ξ T true 0
    (solution_contDiff T hg) hq he (by intro θ;simp [angular])
    (ScaleCartesian.field δ ξ T g) (physicalSource D hδ ξ S hball T)
    (fun x _ _ => hu.continuousAt)
    (fun x hx _ => hG.continuousAt (Metric.isOpen_ball.mem_nhds hx))
    (fun t _ θ _ => by simpa [angular] using field_pullback hδ ξ T g t θ)
    (fun t ht θ _ => by
      simpa [angular] using physicalSource_pullback D hδ ξ S hball hr ht θ)
    hf hs hξ hfdisk

/-- The actual scale weak equation includes the physical center, with its
constructed finite value; no zero-center value or vanishing defect is assumed. -/
theorem physical_scale_weak (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f)
    (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    (∫x : ℂ, ScaleCartesian.field δ ξ T (meanData D hδ ξ S hball) x*
      (Laplacian.laplacian f x+
        Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)*f x))=
    (∫x : ℂ, physicalSource D hδ ξ S hball T x*f x) := by
  have hpot : Continuous (fun x : ℂ =>
      Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)) :=
    Real.continuous_exp.comp
      (PDELibNextR7.MovingProjection.wholeBubble_continuous (sq_pos_of_pos hδ) ξ)
  exact PDELibNextR15.WeakRemovableGeneral.weak_eq Metric.isOpen_ball
    (Metric.mem_ball_self (mul_pos hδ (Real.exp_pos T)))
    ((ScaleCartesian.physical_continuousOn_closedBall D hδ ξ S hball hr).mono
      Metric.ball_subset_closedBall) hpot.continuousOn
    ((physicalSource_continuousOn D hδ ξ S hball hr).mono Metric.ball_subset_closedBall)
    (fun k hk hks hkd hkξ =>
      physical_scale_weak_off_center D hδ ξ S hball hr hk hks hkξ hkd) hf hs hfdisk

/-- Both sides are genuinely Bochner integrable also for tests containing ξ. -/
theorem physical_scale_weak_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f)
    (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    Integrable (fun x : ℂ => ScaleCartesian.field δ ξ T (meanData D hδ ξ S hball) x*
      (Laplacian.laplacian f x+
        Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)*f x)) ∧
    Integrable (fun x : ℂ => physicalSource D hδ ξ S hball T x*f x) := by
  have hpot : Continuous (fun x : ℂ =>
      Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)) :=
    Real.continuous_exp.comp
      (PDELibNextR7.MovingProjection.wholeBubble_continuous (sq_pos_of_pos hδ) ξ)
  exact PDELibNextR15.WeakRemovableBasic.pairings_integrable Metric.isOpen_ball
    ((ScaleCartesian.physical_continuousOn_closedBall D hδ ξ S hball hr).mono
      Metric.ball_subset_closedBall) hpot.continuousOn
    ((physicalSource_continuousOn D hδ ξ S hball hr).mono Metric.ball_subset_closedBall)
    hf hs hfdisk

end PDELibNextR16.ScaleWeak
