import PDELibNextR11.Bubble.TranslationDomain
import PDELibNextR11.Bubble.PhysicalTranslations
import PDELibNextR14.Bubble.PhysicalWeakGeometry
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Genuine translation profile regularity and physical correction sources

Private PDELib R16 implementation by OpenAI Codex. The actual solution-orthogonal
R11 profile has C2 regularity derived from its two proved derivative formulas.
The physical finite-dimensional correction is the existing annular weight times
the genuine translation Jacobi dipole. Its radius-squared pullback is proved,
not assumed. Inherited authorship, provenance and private-use scope are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace PDELibNextR16.TranslationWeakProfile
open PDELibNextR9.OrthogonalInverse
open PDELibNextR7.TranslationCutoff (source source_continuous)
open PDELibNextR7.TranslationGreen (w cw)
open PDELibNextR10.PhysicalOrthogonality (cutoffWeight)
open PDELibNextR10.PhysicalSupport
open PDELibNextR11.PhysicalTranslations (dipole)
open PDELibNextR11.HighWeakTensor (angular)
open PDELibNextR13.PolarDifferential (point)
open PDELibNextR14.PhysicalWeakGeometry

/-- C2 follows from the actual first and second derivatives of the constructed inverse. -/
theorem projected_contDiff (T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ContDiff ℝ 2 (projected T g) := by
  have hd : deriv (projected T g)=projectedSlope T g :=
    funext fun t => (projected_deriv T t hg).deriv
  have hdd : deriv (projectedSlope T g)=fun t =>
      (1-2*PDELibBubble.Jacobi.p t)*projected T g t+g t-coefficient T g*source t :=
    funext fun t => (projected_second_deriv T t hg).deriv
  rw [show (2:ℕ∞ω)=1+1 from rfl,contDiff_succ_iff_deriv]
  refine ⟨fun t => (projected_deriv T t hg).differentiableAt,by simp,?_⟩
  rw [hd,contDiff_one_iff_deriv]
  refine ⟨fun t => (projected_second_deriv T t hg).differentiableAt,?_⟩
  rw [hdd]
  have hp : Continuous PDELibBubble.Jacobi.p :=
    continuous_iff_continuousAt.mpr fun t => (PDELibBubble.Jacobi.dp t).continuousAt
  exact (((continuous_const.sub (continuous_const.mul hp)).mul
    (projected_continuous T hg)).add hg).sub (continuous_const.mul source_continuous)

/-- Actual compact annular right-hand side in one physical translation direction. -/
def corrector (b : Bool) (δ : ℝ) (ξ x : ℂ) : ℝ :=
  cutoffWeight δ (x-ξ)*dipole δ w (if b then 1 else Complex.I) (x-ξ)

@[simp] theorem corrector_center (b : Bool) (δ : ℝ) (ξ : ℂ) :
    corrector b δ ξ ξ=0 := by simp [corrector]

theorem corrector_inner (b : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {x : ℂ}
    (hx : ‖x-ξ‖≤δ*Real.exp (-1)) : corrector b δ ξ x=0 := by
  simp only [corrector,cutoffWeight_inner hδ hx,zero_mul]

theorem corrector_outer (b : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {x : ℂ}
    (hx : δ*Real.exp 1≤‖x-ξ‖) : corrector b δ ξ x=0 := by
  simp only [corrector,cutoffWeight_outer hδ hx,zero_mul]

theorem corrector_continuous (b : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    Continuous (corrector b δ ξ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=ξ
  · subst x
    apply (continuousAt_const : ContinuousAt (fun _ : ℂ => (0:ℝ)) ξ).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds ξ (mul_pos hδ (Real.exp_pos (-1)))] with x hx
    exact corrector_inner b hδ ξ (le_of_lt (by simpa only [Metric.mem_ball,dist_eq_norm] using hx))
  · have hn : ‖x-ξ‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
    have hl : ContinuousAt (fun y : ℂ => PDELibNextR10.PhysicalOrthogonality.logRadius δ ‖y-ξ‖) x :=
      (by fun_prop : ContinuousAt (fun y : ℂ => ‖y-ξ‖/δ) x).log (div_ne_zero hn hδ.ne')
    have hk : ContinuousAt (fun y : ℂ => cutoffWeight δ (y-ξ)) x :=
      (cutoffWeight_continuous hδ).continuousAt.comp (by fun_prop)
    have hd : ContinuousAt (fun y : ℂ =>
        (((if b then 1 else Complex.I):ℂ).re*(y-ξ).re+
          ((if b then 1 else Complex.I):ℂ).im*(y-ξ).im)/‖y-ξ‖) x := by
      apply ContinuousAt.div (g:=fun y : ℂ => ‖y-ξ‖) _ (by fun_prop) hn
      cases b <;> simp only [Bool.false_eq_true,↓reduceIte,Complex.I_re,Complex.I_im,
        Complex.one_re,Complex.one_im,zero_mul,one_mul,zero_add,add_zero] <;> fun_prop
    exact hk.mul ((cw.continuousAt.comp hl).mul hd)

theorem corrector_compactSupport (b : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    HasCompactSupport (corrector b δ ξ) := by
  apply HasCompactSupport.intro (isCompact_closedBall ξ (δ*Real.exp 1))
  intro x hx
  apply corrector_outer b hδ ξ
  exact (lt_of_not_ge (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx)).le

/-- The real physical correction carries exactly the radius-squared Jacobian. -/
theorem corrector_pullback (b : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (t θ : ℝ) :
    (δ*Real.exp t)^2*corrector b δ ξ (point δ ξ t θ)=source t*angular b 1 θ := by
  have hr : δ*Real.exp t≠0 := mul_ne_zero hδ.ne' (Real.exp_ne_zero _)
  have hl : PDELibNextR10.PhysicalOrthogonality.logRadius δ (δ*Real.exp t)=t := by
    simp only [PDELibNextR10.PhysicalOrthogonality.logRadius,
      mul_div_cancel_left₀ _ hδ.ne',Real.log_exp]
  cases b <;>
    simp only [corrector,cutoffWeight,dipole,point_distance hδ ξ t θ,
      point_re,point_im,hl,Bool.false_eq_true,↓reduceIte,Complex.I_re,Complex.I_im,
      Complex.one_re,Complex.one_im,zero_mul,one_mul,zero_add,add_zero,angular,source]
  all_goals field_simp

end PDELibNextR16.TranslationWeakProfile
