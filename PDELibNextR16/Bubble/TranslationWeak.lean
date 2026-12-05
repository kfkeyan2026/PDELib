import PDELibNextR16.Bubble.TranslationWeakSource
import PDELibNextR16.Bubble.TranslationCartesian
import PDELibNextR16.Bubble.LowWeakPhysical
import PDELibNextR15.Bubble.WeakRemovableGeneral

/-!
# Actual two-direction translation weak PDE, including its center

Private PDELib R16 implementation by OpenAI Codex. The precise R11 constructed
solution-orthogonal profiles are transported from their genuine ODEs to the
Cartesian plane, then the proved continuous-center removability theorem removes
the puncture. Source and field are the original local objects; this is not a
noncircular-domain right inverse. Inherited attribution and private scope apply.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR16.TranslationWeak
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR11.TranslationDomain
open PDELibNextR11.HighWeakTensor (angular)
open PDELibNextR13.PolarDifferential (point)
open PDELibNextR14.PhysicalWeakGeometry (adjoint)
open TranslationWeakSource
open TranslationCartesian (component physicalField)

theorem trig_bound (b : Bool) (θ : ℝ) : |FullSource.trig b θ|≤1 := by
  cases b
  · exact Real.abs_sin_le_one θ
  · exact Real.abs_cos_le_one θ

theorem angular_periodic (b : Bool) : Function.Periodic (angular b 1) (2*Real.pi) := by
  intro θ
  cases b
  · simpa only [angular,Bool.false_eq_true,↓reduceIte,one_mul] using Real.sin_add_two_pi θ
  · simpa only [angular,↓reduceIte,one_mul] using Real.cos_add_two_pi θ

/-- The exact component has no angular branch cut. -/
theorem component_pullback (b : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (v : ℝ → ℝ) (t θ : ℝ) :
    component b δ ξ v (point δ ξ t θ)=v t*angular b 1 θ := by
  change v (PDELibNextR14.PhysicalWeakGeometry.logRadius δ ξ (point δ ξ t θ))*
    FullSource.direction b ξ (point δ ξ t θ)=_
  rw [PDELibNextR14.PhysicalWeakGeometry.logRadius_point hδ ξ t θ,
    FullSource.direction_pullback b hδ ξ t θ]

theorem component_continuous (b : Bool) (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) : Continuous (component b δ ξ (profile b D hδ ξ S hball T)) :=
  TranslationCartesian.component_continuous b hδ ξ
    (profile_contDiff b D hδ ξ S hball T).continuous
    (solution_inner_limit D hδ ξ S hball hr (FullSource.trig_continuous b)
      (fun θ _ => trig_bound b θ))

/-- Genuine Cartesian weak PDE off the center, obtained from the actual radial ODE. -/
theorem component_off_center (b : Bool) (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) (hξ : ξ∉tsupport f)
    (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    (∫x : ℂ,component b δ ξ (profile b D hδ ξ S hball T) x*adjoint δ ξ f x)=
      ∫x : ℂ,physicalSource b D hδ ξ S hball T x*f x := by
  have hg : ContinuousOn (physicalSource b D hδ ξ S hball T)
      (Metric.ball ξ (δ*Real.exp T)) :=
    (physicalSource_continuousOn b D hδ ξ S hball hr).mono Metric.ball_subset_closedBall
  exact LowWeakPhysical.off_center hδ ξ T b 1
    (profile_contDiff b D hδ ξ S hball T)
    (forcing_continuous b D hδ ξ S hball T)
    (profile_equation b D hδ ξ S hball T) (angular_periodic b)
    (component b δ ξ (profile b D hδ ξ S hball T)) (physicalSource b D hδ ξ S hball T)
    (fun x _ _ => (component_continuous b D hδ ξ S hball hr).continuousAt)
    (fun x hx _ => hg.continuousAt (Metric.isOpen_ball.mem_nhds hx))
    (fun t _ θ _ => component_pullback b hδ ξ _ t θ)
    (fun t ht θ _ => physicalSource_pullback b D hδ ξ S hball hr ht θ)
    hf hs hξ hfdisk

/-- Both actual pairings are integrable and equal for all compact C2 disk tests,
including tests whose closed support contains the center. -/
theorem component_weak_integrable (b : Bool) (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    Integrable (fun x : ℂ => component b δ ξ (profile b D hδ ξ S hball T) x*adjoint δ ξ f x) ∧
    Integrable (fun x : ℂ => physicalSource b D hδ ξ S hball T x*f x) ∧
    (∫x : ℂ,component b δ ξ (profile b D hδ ξ S hball T) x*adjoint δ ξ f x)=
      ∫x : ℂ,physicalSource b D hδ ξ S hball T x*f x := by
  have hpot : Continuous (fun x : ℂ => Real.exp
      (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)) :=
    Real.continuous_exp.comp (PDELibNextR7.MovingProjection.wholeBubble_continuous (sq_pos_of_pos hδ) ξ)
  exact PDELibNextR15.WeakRemovableGeneral.weak_eq_integrable Metric.isOpen_ball
    (Metric.mem_ball_self (mul_pos hδ (Real.exp_pos T)))
    (component_continuous b D hδ ξ S hball hr).continuousOn hpot.continuousOn
    ((physicalSource_continuousOn b D hδ ξ S hball hr).mono Metric.ball_subset_closedBall)
    (fun φ hφ hφs hφd hφξ => component_off_center b D hδ ξ S hball hr hφ hφs hφξ hφd)
    hf hs hfdisk

/-- The actual sum of the two first-harmonic sources and compact corrections. -/
def totalSource (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) (x : ℂ) : ℝ :=
  physicalSource true D hδ ξ S hball T x+physicalSource false D hδ ξ S hball T x

/-- The existing physical translation field satisfies both component equations
simultaneously, with genuine volume integrability and no center exclusion. -/
theorem physical_weak_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    Integrable (fun x : ℂ => physicalField D hδ ξ S hball T x*adjoint δ ξ f x) ∧
    Integrable (fun x : ℂ => totalSource D hδ ξ S hball T x*f x) ∧
    (∫x : ℂ,physicalField D hδ ξ S hball T x*adjoint δ ξ f x)=
      ∫x : ℂ,totalSource D hδ ξ S hball T x*f x := by
  obtain ⟨hi₀,hg₀,he₀⟩ := component_weak_integrable true D hδ ξ S hball hr hf hs hfdisk
  obtain ⟨hi₁,hg₁,he₁⟩ := component_weak_integrable false D hδ ξ S hball hr hf hs hfdisk
  have A : (fun x : ℂ => physicalField D hδ ξ S hball T x*adjoint δ ξ f x)=
      (fun x : ℂ => component true δ ξ (profile true D hδ ξ S hball T) x*adjoint δ ξ f x+
        component false δ ξ (profile false D hδ ξ S hball T) x*adjoint δ ξ f x) := by
    funext x
    change (_+_)*_= _
    rw [add_mul]
    rfl
  have B : (fun x : ℂ => totalSource D hδ ξ S hball T x*f x)=
      (fun x : ℂ => physicalSource true D hδ ξ S hball T x*f x+
        physicalSource false D hδ ξ S hball T x*f x) := by
    funext x
    exact add_mul _ _ _
  rw [A,B]
  exact ⟨hi₀.add hi₁,hg₀.add hg₁,by rw [integral_add hi₀ hi₁,integral_add hg₀ hg₁,he₀,he₁]⟩

end PDELibNextR16.TranslationWeak
