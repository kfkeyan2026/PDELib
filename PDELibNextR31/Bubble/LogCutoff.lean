import PDELibNextR29.Bubble.SmoothBubbleBasis
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Actual smooth logarithmic radial cutoff

Original private PDELib R31 proofs by OpenAI Codex (contributor log_cutoff_r31).
The real transition function is Mathlib's genuine smoothTransition (Mathlib
contributors). The logarithmic radial coordinate is made harmless at its
centre because the resulting field is identically one on an actual ball.
No desired regularity or energy estimate is supplied as data.
Preserve inherited PDELib, Mathlib and DifferentialGeometry author notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid NormedSpace.toModule UniformSpace.toTopologicalSpace PseudoMetricSpace.toUniformSpace NormedAlgebra.toNormedSpace
open Set Metric Filter
open scoped Topology RealInnerProductSpace
namespace PDELibNextR31.LogCutoff

/-- Squared radius avoids a separate derivative of the norm. -/
def argument (a T : ℝ) (ξ z : ℂ) : ℝ :=
  1-Real.log (‖z-ξ‖^2/a^2)/(2*T)

def cutoff (a T : ℝ) (ξ z : ℂ) : ℝ :=
  Real.smoothTransition (argument a T ξ z)

theorem cutoff_nonneg (a T : ℝ) (ξ z : ℂ) : 0≤cutoff a T ξ z :=
  Real.smoothTransition.nonneg _

theorem cutoff_le_one (a T : ℝ) (ξ z : ℂ) : cutoff a T ξ z≤1 :=
  Real.smoothTransition.le_one _

@[simp] theorem cutoff_center (a T : ℝ) (ξ : ℂ) : cutoff a T ξ ξ=1 := by
  simp [cutoff,argument]

/-- The actual whole inner ball is unchanged. -/
theorem cutoff_one {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ : ℂ) {z : ℂ}
    (hz : ‖z-ξ‖≤a) : cutoff a T ξ z=1 := by
  apply Real.smoothTransition.one_of_one_le
  unfold argument
  have hrat : ‖z-ξ‖^2/a^2≤1 := (div_le_one (by positivity)).mpr
    (sq_le_sq₀ (norm_nonneg _) ha.le |>.mpr hz)
  have hl : Real.log (‖z-ξ‖^2/a^2)≤0 := Real.log_nonpos (by positivity) hrat
  have hd := div_nonpos_of_nonpos_of_nonneg hl (by positivity : 0≤2*T)
  linarith

theorem cutoff_zero {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ : ℂ) {z : ℂ}
    (hz : a*Real.exp T≤‖z-ξ‖) : cutoff a T ξ z=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  unfold argument
  have he : 0<a*Real.exp T := by positivity
  have hrat : Real.exp (2*T)≤‖z-ξ‖^2/a^2 := by
    apply (le_div_iff₀ (by positivity : 0<a^2)).mpr
    have hs := (sq_le_sq₀ he.le (norm_nonneg _) ).mpr hz
    rw [mul_pow] at hs
    rw [show Real.exp (2*T)=(Real.exp T)^2 by rw [←Real.exp_nat_mul]; congr 1]
    nlinarith
  have hl := Real.log_le_log (Real.exp_pos (2*T)) hrat
  rw [Real.log_exp] at hl
  have hd : 1≤Real.log (‖z-ξ‖^2/a^2)/(2*T) :=
    (one_le_div (by positivity)).mpr hl
  linarith

/-- True smoothness at the centre follows from the locally constant field. -/
theorem cutoff_smooth {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ : ℂ) (n : ℕ∞) :
    ContDiff ℝ n (cutoff a T ξ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z=ξ
  · subst z
    apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds ξ ha] with z hz
    exact cutoff_one ha hT ξ (by simpa only [mem_ball,dist_eq_norm] using (show ‖z-ξ‖<a by simpa only [mem_ball,dist_eq_norm] using hz).le)
  · have hn : ‖z-ξ‖^2/a^2≠0 := by
      exact div_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)))
        (pow_ne_zero _ ha.ne')
    apply Real.smoothTransition.contDiffAt.comp z
    exact contDiffAt_const.sub
      ((((contDiffAt_id.sub contDiffAt_const).norm_sq ℂ).div_const (a^2)).log hn |>.div_const (2*T))

theorem cutoff_tsupport {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ : ℂ) :
    tsupport (cutoff a T ξ)⊆closedBall ξ (a*Real.exp T) := by
  apply closure_minimal
  · intro z hz
    rw [mem_closedBall,dist_eq_norm]
    by_contra hn
    exact hz (cutoff_zero ha hT ξ (lt_of_not_ge hn).le)
  · exact isClosed_closedBall

theorem cutoff_compact {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ : ℂ) :
    HasCompactSupport (cutoff a T ξ) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall ξ (a*Real.exp T)) isClosed_closure
    (cutoff_tsupport ha hT ξ)

/-- The actual spatial derivative vanishes throughout the open inner ball. -/
theorem cutoff_fderiv_zero_inner {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ z : ℂ)
    (hz : ‖z-ξ‖<a) : fderiv ℝ (cutoff a T ξ) z=0 := by
  have hlocal : cutoff a T ξ =ᶠ[𝓝 z] (fun _ => (1:ℝ)) := by
    filter_upwards [isOpen_ball.mem_nhds (show z∈ball ξ a by simpa [mem_ball,dist_eq_norm] using hz)] with x hx
    apply cutoff_one ha hT ξ
    exact (show ‖x-ξ‖<a by simpa [mem_ball,dist_eq_norm] using hx).le
  rw [hlocal.fderiv_eq]
  exact fderiv_const_apply _

/-- Genuine logarithmic radial coordinate away from the centre. -/
theorem argument_eq {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ z : ℂ) (hz : z≠ξ) :
    argument a T ξ z=1-(Real.log ‖z-ξ‖-Real.log a)/T := by
  have hn : ‖z-ξ‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  unfold argument
  rw [Real.log_div (pow_ne_zero _ hn) (pow_ne_zero _ ha.ne'),Real.log_pow,Real.log_pow]
  field_simp; ring

/-- Actual parameter-free derivative of the logarithmic radial coordinate. -/
theorem argument_hasFDerivAt {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ z : ℂ)
    (hz : z≠ξ) :
    HasFDerivAt (argument a T ξ)
      ((-(T*‖z-ξ‖^2)⁻¹) • innerSL ℝ (z-ξ)) z := by
  have hn : ‖z-ξ‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  have hd := ((((hasFDerivAt_id z).sub_const ξ).norm_sq).mul_const (a^2)⁻¹).log
    (mul_ne_zero (pow_ne_zero _ hn) (inv_ne_zero (pow_ne_zero _ ha.ne')))
  have hs := (hd.mul_const (2*T)⁻¹).const_sub 1
  simp only [id_eq,←div_eq_mul_inv] at hs
  change HasFDerivAt (argument a T ξ) _ z at hs
  convert hs using 1
  ext v
  simp only [neg_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,smul_eq_mul]
  field_simp; ring

/-- Exact actual spatial derivative of the smooth cutoff. -/
theorem cutoff_fderiv_apply {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ z v : ℂ)
    (hz : z≠ξ) :
    fderiv ℝ (cutoff a T ξ) z v=
      -(deriv Real.smoothTransition (argument a T ξ z))/(T*‖z-ξ‖^2)*inner ℝ (z-ξ) v := by
  have hs := ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable (by norm_num) (argument a T ξ z)).hasDerivAt
  have hd := hs.comp_hasFDerivAt z (argument_hasFDerivAt ha hT ξ z hz)
  rw [show fderiv ℝ (cutoff a T ξ) z= _ from hd.fderiv]
  simp only [smul_apply,innerSL_apply_apply,smul_eq_mul]
  ring

end PDELibNextR31.LogCutoff
