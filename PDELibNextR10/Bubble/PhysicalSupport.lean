import PDELibNextR10.Bubble.PhysicalOrthogonality

/-!
# Compact annular support and integrability of the physical Jacobi pairing

Original private PDELib proofs, 2026. The actual planar density is continuous,
vanishes in a neighbourhood of the origin and outside a compact annulus, hence
is Bochner integrable. Thus the physical orthogonality identity is not a
consequence of the default value assigned to a nonintegrable integral.
Mathlib's support, continuity and locally finite volume infrastructure is reused.
The normalized cutoff is annular, rather than a ball cutoff equal to one near
its centre. All inherited authorship and source notices remain applicable.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR10.PhysicalSupport
open PDELibNextR10.PhysicalOrthogonality
open PDELibNextR7.TranslationGreen (w cw)
open PDELibNextR7.TranslationCutoff (cutoff cutoff_zero cutoff_nonneg cutoff_continuous)

@[simp] theorem density_zero (δ : ℝ) (v : ℝ → ℝ) : density δ v 0=0 := by
  simp [density,cutoffWeight,dipole]

@[simp] theorem cutoffWeight_zero (δ : ℝ) : cutoffWeight δ 0=0 := by
  simp [cutoffWeight]

theorem cutoffWeight_inner {δ : ℝ} (hδ : 0<δ) {z : ℂ}
    (hz : ‖z‖≤δ*Real.exp (-1)) : cutoffWeight δ z=0 := by
  by_cases h0 : z=0
  · subst z;exact cutoffWeight_zero δ
  have hn : 0<‖z‖ := norm_pos_iff.mpr h0
  have hr : ‖z‖/δ≤Real.exp (-1) := (div_le_iff₀ hδ).mpr (by simpa [mul_comm] using hz)
  have hl : logRadius δ ‖z‖≤-1 := by
    simpa only [logRadius,Real.log_exp] using Real.log_le_log (div_pos hn hδ) hr
  have hc := cutoff_zero (le_trans (by linarith : 1≤-logRadius δ ‖z‖) (neg_le_abs _))
  simp [cutoffWeight,hc]

theorem cutoffWeight_outer {δ : ℝ} (hδ : 0<δ) {z : ℂ}
    (hz : δ*Real.exp 1≤‖z‖) : cutoffWeight δ z=0 := by
  have hr : Real.exp 1≤‖z‖/δ := (le_div_iff₀ hδ).mpr (by simpa [mul_comm] using hz)
  have hl : 1≤logRadius δ ‖z‖ := by
    simpa only [logRadius,Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hr
  have hc := cutoff_zero (le_trans hl (le_abs_self _))
  simp [cutoffWeight,hc]

theorem cutoffWeight_continuous {δ : ℝ} (hδ : 0<δ) : Continuous (cutoffWeight δ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z=0
  · subst z
    apply (continuousAt_const : ContinuousAt (fun _ : ℂ => (0:ℝ)) 0).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (mul_pos hδ (Real.exp_pos (-1)))] with z hz
    have H : ‖z‖<δ*Real.exp (-1) := by simpa only [mem_ball,dist_zero_right] using hz
    exact cutoffWeight_inner hδ H.le
  · have hn : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
    have hl : ContinuousAt (fun z : ℂ => logRadius δ ‖z‖) z :=
      (continuous_norm.continuousAt.div_const δ).log (div_ne_zero hn hδ.ne')
    exact (cutoff_continuous.continuousAt.comp hl).div
      (continuous_norm.continuousAt.pow 2) (pow_ne_zero 2 hn)

theorem density_inner {δ : ℝ} (hδ : 0<δ) (v : ℝ → ℝ) {z : ℂ}
    (hz : ‖z‖≤δ*Real.exp (-1)) : density δ v z=0 := by
  simp only [density,cutoffWeight_inner hδ hz,zero_mul]

theorem density_outer {δ : ℝ} (hδ : 0<δ) (v : ℝ → ℝ) {z : ℂ}
    (hz : δ*Real.exp 1≤‖z‖) : density δ v z=0 := by
  simp only [density,cutoffWeight_outer hδ hz,zero_mul]

/-- The actual planar support avoids both zero and infinity. -/
theorem density_support {δ : ℝ} (hδ : 0<δ) (v : ℝ → ℝ) :
    Function.support (density δ v) ⊆ {z : ℂ | δ*Real.exp (-1)≤‖z‖ ∧ ‖z‖≤δ*Real.exp 1} := by
  intro z hz
  constructor
  · by_contra h
    exact hz (density_inner hδ v (le_of_lt (not_le.mp h)))
  · by_contra h
    exact hz (density_outer hδ v (le_of_lt (not_le.mp h)))

theorem density_continuousAt {δ : ℝ} (hδ : 0<δ) {v : ℝ → ℝ} (hv : Continuous v)
    {z : ℂ} (hz : z≠0) : ContinuousAt (density δ v) z := by
  have hn : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
  have hl : ContinuousAt (fun z : ℂ => logRadius δ ‖z‖) z :=
    (continuous_norm.continuousAt.div_const δ).log (div_ne_zero hn hδ.ne')
  have hk : ContinuousAt (fun z : ℂ => cutoffWeight δ z) z :=
    (cutoff_continuous.continuousAt.comp hl).div (continuous_norm.continuousAt.pow 2) (pow_ne_zero 2 hn)
  have hd : ContinuousAt (fun z : ℂ => z.re/‖z‖) z :=
    Complex.continuous_re.continuousAt.div continuous_norm.continuousAt hn
  exact (hk.mul ((cw.continuousAt.comp hl).mul hd)).mul ((hv.continuousAt.comp hl).mul hd)

/-- Continuity at zero follows from the actual empty inner annulus. -/
theorem density_continuous {δ : ℝ} (hδ : 0<δ) {v : ℝ → ℝ} (hv : Continuous v) :
    Continuous (density δ v) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z=0
  · subst z
    apply (continuousAt_const : ContinuousAt (fun _ : ℂ => (0:ℝ)) 0).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (mul_pos hδ (Real.exp_pos (-1)))] with z hz
    have H : ‖z‖<δ*Real.exp (-1) := by simpa only [mem_ball,dist_zero_right] using hz
    exact density_inner hδ v H.le
  · exact density_continuousAt hδ hv hz

theorem density_compactSupport {δ : ℝ} (hδ : 0<δ) (v : ℝ → ℝ) :
    HasCompactSupport (density δ v) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℂ) (δ*Real.exp 1))
  intro z hz
  have H : δ*Real.exp 1<‖z‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hz
  exact density_outer hδ v H.le

/-- In particular every continuous orthogonal Green response has a genuine
integrable physical-area density. -/
theorem density_integrable {δ : ℝ} (hδ : 0<δ) {v : ℝ → ℝ} (hv : Continuous v) :
    Integrable (density δ v) :=
  (density_continuous hδ hv).integrable_of_hasCompactSupport (density_compactSupport hδ v)

def normalizedCutoff (δ : ℝ) (z : ℂ) : ℝ :=
  δ^2*Real.exp (-2)*cutoffWeight δ z

theorem normalizedCutoff_nonneg (δ : ℝ) (z : ℂ) : 0≤normalizedCutoff δ z := by
  unfold normalizedCutoff cutoffWeight
  exact mul_nonneg (mul_nonneg (sq_nonneg δ) (Real.exp_pos _).le)
    (div_nonneg (cutoff_nonneg _) (sq_nonneg _))

/-- A bona fide nonnegative annular cutoff bounded by one. -/
theorem normalizedCutoff_le_one {δ : ℝ} (hδ : 0<δ) (z : ℂ) : normalizedCutoff δ z≤1 := by
  by_cases hz : ‖z‖≤δ*Real.exp (-1)
  · simp [normalizedCutoff,cutoffWeight_inner hδ hz]
  have hp : 0<δ*Real.exp (-1) := mul_pos hδ (Real.exp_pos _)
  have hn : 0<‖z‖ := lt_trans hp (not_le.mp hz)
  have he : δ^2*Real.exp (-2)=(δ*Real.exp (-1))^2 := by
    rw [show (-2:ℝ)=-1+-1 by norm_num,Real.exp_add]
    ring
  have H : δ^2*Real.exp (-2)≤‖z‖^2 := by
    rw [he]
    exact pow_le_pow_left₀ hp.le (not_le.mp hz).le 2
  have hc : cutoff (logRadius δ ‖z‖)≤1 := by
    unfold cutoff
    exact max_le (by norm_num) (by linarith [abs_nonneg (logRadius δ ‖z‖)])
  unfold normalizedCutoff cutoffWeight
  rw [←mul_div_assoc]
  apply (div_le_one (sq_pos_of_pos hn)).mpr
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (mul_one _)|>.trans H

theorem normalizedCutoff_continuous {δ : ℝ} (hδ : 0<δ) : Continuous (normalizedCutoff δ) :=
  continuous_const.mul (cutoffWeight_continuous hδ)

/-- The cutoff is nonzero at the genuine physical bubble scale. -/
theorem normalizedCutoff_at_scale {δ : ℝ} (hδ : 0<δ) :
    normalizedCutoff δ (δ:ℂ)=Real.exp (-2) := by
  simp only [normalizedCutoff,cutoffWeight,logRadius,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hδ,div_self hδ.ne',Real.log_one,cutoff,abs_zero,sub_zero,max_eq_right (by norm_num : (0:ℝ)≤1)]
  field_simp

end PDELibNextR10.PhysicalSupport
