import PDELibNextR13.Bubble.PolarSupport
import PDELibNextR19.Bubble.ClassicalFourierCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Actual Cartesian annular tests for Fourier extraction

Original private PDELib R21 proofs, 2026. Author: annular_test_r21 implementation
agent. The test is an explicit function, not a hypothesized inverse coordinate
map. Its normalized complex direction avoids any branch of the argument.
Inherited PDELib and Mathlib authorship is retained; personal research use only.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace PDELibNextR21.AnnularTest
open PDELibNextR13.PolarDifferential PDELibNextR13.PolarSupport
open PDELibNextR19.ClassicalFourier PDELibNextR19.ClassicalFourierCalculus

/-- The angular Fourier factor expressed without a branch of `arg`. -/
def angular (ξ : ℂ) (b : Bool) (n : ℕ) (x : ℂ) : ℝ :=
  if b then (((x-ξ)/(‖x-ξ‖:ℂ))^n).re else (((x-ξ)/(‖x-ξ‖:ℂ))^n).im

/-- An actual Cartesian test, set to zero at the center. -/
def test (δ : ℝ) (ξ : ℂ) (η : ℝ → ℝ) (b : Bool) (n : ℕ) (x : ℂ) : ℝ :=
  if x=ξ then 0 else η (Real.log (‖x-ξ‖/δ))*angular ξ b n x

theorem test_center (δ : ℝ) (ξ : ℂ) (η : ℝ → ℝ) (b : Bool) (n : ℕ) :
    test δ ξ η b n ξ=0 := by simp [test]

theorem angular_point {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (b : Bool) (n : ℕ)
    (t θ : ℝ) : angular ξ b n (point δ ξ t θ)=trig b n θ := by
  have hr : (δ*Real.exp t:ℂ)≠0 := by exact_mod_cast (mul_pos hδ (Real.exp_pos t)).ne'
  have E : (point δ ξ t θ-ξ)/(‖point δ ξ t θ-ξ‖:ℂ)=
      Complex.exp ((θ:ℂ)*Complex.I) := by
    rw [point_distance hδ,point_eq_circlePoint]
    simp only [PDELibNextR8.FourierSource.circlePoint,add_sub_cancel_left]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hδ.ne']
  have H : (Complex.exp ((θ:ℂ)*Complex.I))^n=
      Complex.exp (((n:ℝ)*θ:ℝ)*Complex.I) := by
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [angular,E,H,trig]
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    exact Complex.exp_ofReal_mul_I_im _
  · simp only [ite_true]
    exact Complex.exp_ofReal_mul_I_re _

theorem test_pullback {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (η : ℝ → ℝ)
    (b : Bool) (n : ℕ) (t θ : ℝ) :
    test δ ξ η b n (point δ ξ t θ)=η t*trig b n θ := by
  have hn : point δ ξ t θ≠ξ := by
    intro H
    have K := point_distance hδ ξ t θ
    rw [H,sub_self,norm_zero] at K
    exact (mul_pos hδ (Real.exp_pos t)).ne' K.symm
  rw [test,ite_eq_right hn,point_distance hδ,angular_point hδ]
  rw [mul_div_cancel_left₀ (Real.exp t) hδ.ne',Real.log_exp]

theorem radial_mem_of_test_ne_zero {δ : ℝ} {ξ x : ℂ} {η : ℝ → ℝ}
    {b : Bool} {n : ℕ} (hx : test δ ξ η b n x≠0) :
    x≠ξ ∧ Real.log (‖x-ξ‖/δ)∈tsupport η := by
  have hn : x≠ξ := by intro H; subst x; exact hx (test_center δ ξ η b n)
  refine ⟨hn,subset_tsupport _ ?_⟩
  change η (Real.log (‖x-ξ‖/δ))≠0
  intro H
  exact hx (by simp [test,hn,H])

/-- A genuine radial support interval gives a positive Cartesian annulus. -/
theorem test_support_annulus {δ a c : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {η : ℝ → ℝ} (hη : tsupport η⊆Icc a c) (b : Bool) (n : ℕ) :
    tsupport (test δ ξ η b n)⊆
      {x | δ*Real.exp a≤‖x-ξ‖ ∧ ‖x-ξ‖≤δ*Real.exp c} := by
  apply closure_minimal
  · intro x hx
    obtain ⟨hn,hm⟩ := radial_mem_of_test_ne_zero hx
    have hp : 0<‖x-ξ‖/δ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) hδ
    have H := hη hm
    have E : δ*Real.exp (Real.log (‖x-ξ‖/δ))=‖x-ξ‖ := by
      rw [Real.exp_log hp,mul_div_cancel₀ _ hδ.ne']
    constructor
    · rw [←E]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr H.1) hδ.le
    · rw [←E]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr H.2) hδ.le
  · exact (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)

theorem compact_radial_bounds {η : ℝ → ℝ} (hη : HasCompactSupport η) :
    ∃ a c : ℝ, tsupport η⊆Icc a c := by
  obtain ⟨a,ha⟩ := hη.bddBelow
  obtain ⟨c,hc⟩ := hη.bddAbove
  exact ⟨a,c,fun _ hx => ⟨ha hx,hc hx⟩⟩

theorem test_compact {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {η : ℝ → ℝ}
    (hη : HasCompactSupport η) (b : Bool) (n : ℕ) :
    HasCompactSupport (test δ ξ η b n) := by
  obtain ⟨a,c,hac⟩ := compact_radial_bounds hη
  apply (isCompact_closedBall ξ (δ*Real.exp c)).of_isClosed_subset
    (isClosed_tsupport _)
  intro x hx
  simpa only [Metric.mem_closedBall,dist_eq_norm] using
    (test_support_annulus hδ ξ hac b n hx).2

theorem test_zero_near_center {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {η : ℝ → ℝ}
    (hη : HasCompactSupport η) (b : Bool) (n : ℕ) :
    test δ ξ η b n =ᶠ[𝓝 ξ] fun _ => 0 := by
  obtain ⟨a,c,hac⟩ := compact_radial_bounds hη
  filter_upwards [Metric.ball_mem_nhds ξ (mul_pos hδ (Real.exp_pos a))] with x hx
  apply image_eq_zero_of_notMem_tsupport
  intro H
  have K := (test_support_annulus hδ ξ hac b n H).1
  rw [Metric.mem_ball,dist_eq_norm] at hx
  exact (not_lt_of_ge K) hx

/-- Compact radial support strictly below `T` gives genuine open-disk support. -/
theorem test_support_ball {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {η : ℝ → ℝ}
    (hη : HasCompactSupport η) (hs : tsupport η⊆Iio T) (b : Bool) (n : ℕ) :
    tsupport (test δ ξ η b n)⊆Metric.ball ξ (δ*Real.exp T) := by
  by_cases he : (tsupport η).Nonempty
  · obtain ⟨a,ha⟩ := hη.bddBelow
    obtain ⟨c,hc⟩ := hη.exists_isGreatest he
    have hct : c<T := hs hc.1
    intro x hx
    have H := (test_support_annulus hδ ξ (fun _ hz => ⟨ha hz,hc.2 hz⟩) b n hx).2
    rw [Metric.mem_ball,dist_eq_norm]
    exact H.trans_lt (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hct) hδ)
  · have heq : η=0 := by
      funext t
      apply image_eq_zero_of_notMem_tsupport
      intro ht
      exact he ⟨t,ht⟩
    subst η
    have H : test δ ξ (0 : ℝ → ℝ) b n=0 := by funext x; simp [test]
    rw [H]
    simp

end PDELibNextR21.AnnularTest
