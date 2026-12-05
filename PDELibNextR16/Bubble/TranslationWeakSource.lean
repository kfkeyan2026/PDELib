import PDELibNextR16.Bubble.FullSource
import PDELibNextR16.Bubble.TranslationWeakProfile

/-!
# Actual physical source for each solution-orthogonal translation channel

Private PDELib R16 implementation by OpenAI Codex. Original-domain first circle
coefficients and the actual constructed multiplier define the physical source.
Continuity across the center and the radius-squared pullback are proved from
actual coefficients and the compact annular Jacobi correction. No desired PDE
or inverse is assumed. Retain inherited attribution and private research scope.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR16.TranslationWeakSource
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR11 TranslationDomain
open PDELibNextR11.HighWeakTensor (angular)
open PDELibNextR13.PolarDifferential (point)
open FullSource (trig firstSource)
open TranslationWeakProfile (corrector)

/-- The exact R11 solution-orthogonal translation profile. -/
def profile (b : Bool) (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) : ℝ → ℝ :=
  solution D hδ ξ S hball T (trig b)

/-- Global extension-side radial source, used only where its circles are allowed. -/
def forcing (b : Bool) (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) (t : ℝ) : ℝ :=
  data D hδ ξ S hball (trig b) t-
    multiplier D hδ ξ S hball T (trig b)*PDELibNextR7.TranslationCutoff.source t

/-- Original-domain physical first harmonic with the actual compact correction. -/
def physicalSource (b : Bool) (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) (x : ℂ) : ℝ :=
  firstSource b ξ (physicalData D (δ^2) ξ S) x-
    multiplier D hδ ξ S hball T (trig b)*corrector b δ ξ x

theorem profile_contDiff (b : Bool) (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) :
    ContDiff ℝ 2 (profile b D hδ ξ S hball T) :=
  TranslationWeakProfile.projected_contDiff T (data_continuous D hδ ξ S hball (FullSource.trig_continuous b))

theorem forcing_continuous (b : Bool) (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) :
    Continuous (forcing b D hδ ξ S hball T) :=
  (data_continuous D hδ ξ S hball (FullSource.trig_continuous b)).sub
    (continuous_const.mul PDELibNextR7.TranslationCutoff.source_continuous)

theorem profile_equation (b : Bool) (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T t : ℝ) :
    deriv (deriv (profile b D hδ ξ S hball T)) t+
      (2*PDELibBubble.Jacobi.p t-(1:ℝ)^2)*profile b D hδ ξ S hball T t=
      forcing b D hδ ξ S hball T t := by
  simpa only [one_pow,profile,forcing,TranslationDomain.solution,TranslationDomain.multiplier] using PDELibNextR9.OrthogonalInverse.right_inverse T t
    (data_continuous D hδ ξ S hball (FullSource.trig_continuous b))

@[simp] theorem physicalSource_center (b : Bool) (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) :
    physicalSource b D hδ ξ S hball T ξ=0 := by
  simp only [physicalSource,FullSource.firstSource_center,TranslationWeakProfile.corrector_center,
    mul_zero,sub_self]

theorem physicalSource_continuousOn (b : Bool) (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) :
    ContinuousOn (physicalSource b D hδ ξ S hball T) (Metric.closedBall ξ (δ*Real.exp T)) :=
  (FullSource.physical_first_continuousOn D hδ ξ S hball hr b).sub
    (continuousOn_const.mul (TranslationWeakProfile.corrector_continuous b hδ ξ).continuousOn)

/-- Pullback equals the exact actual radial equation's source on allowed circles. -/
theorem physicalSource_pullback (b : Bool) (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) (θ : ℝ) :
    (δ*Real.exp t)^2*physicalSource b D hδ ξ S hball T (point δ ξ t θ)=
      forcing b D hδ ξ S hball T t*angular b 1 θ := by
  unfold physicalSource forcing
  rw [mul_sub,FullSource.firstSource_pullback b hδ ξ,
    mul_left_comm ((δ*Real.exp t)^2) _ _,TranslationWeakProfile.corrector_pullback b hδ ξ,
    data_agrees D hδ ξ S hball hr ht]
  ring

end PDELibNextR16.TranslationWeakSource
