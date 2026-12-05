import PDELibNextR7.Bubble.FiniteModeInverse
import PDELibNextR7.Bubble.ProjectionWeightedResidual

/-!
# A smooth translation forcing present arbitrarily near the bubble centre

Original private PDELib proofs, 2026, reusing the R6 Cartesian translation kernel
and R7 Laplacian linearity. This exact family is a genuine full-disk classical
solution with non-inner-zero forcing. It also detects the small translation
resonance: its weighted forcing is O(a), whereas its solution need not be small.
No full complement inverse or arbitrary-source centre regularity is asserted.
-/
noncomputable section
open Real Set
open scoped ContDiff
namespace PDELibNextR8.DipoleSmoothSource
open PDELibBubble.Disk
open PDELibNextR6.Bubble
open PDELibNextR7.Nonlinear.Exponential
open PDELibNextR7.FiniteModeInverse (cartesianC2_of_contDiff)

def solution (a x y : ℝ) := 2*Real.sqrt a*((1+a)*translationX a x y-x)
def forcing (a x y : ℝ) := -(2*Real.sqrt a)*potential a x y*x

theorem solution_smooth {a : ℝ} (ha : 0<a) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => solution a z.1 z.2) := by
  unfold solution translationX radiusSq
  fun_prop (disch := intros; positivity)

theorem forcing_smooth {a : ℝ} (ha : 0<a) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => forcing a z.1 z.2) := by
  unfold forcing potential radiusSq
  fun_prop (disch := intros; positivity)

theorem equation {a : ℝ} (ha : 0<a) (x y : ℝ) :
    lap (solution a) x y+potential a x y*solution a x y=forcing a x y := by
  have K : CartesianC2 (translationX a) := cartesianC2_of_contDiff (by
    unfold translationX radiusSq
    fun_prop (disch := intros; positivity))
  have E := translationX_equation ha x y
  have DX : deriv (fun s => (1+a)*translationX a s y-s)=
      (fun s => (1+a)*deriv (fun t => translationX a t y) s-1) := by
    funext s
    exact (((K.dx s y).hasDerivAt.const_mul (1+a)).sub (hasDerivAt_id s)).deriv
  unfold solution lap
  simp only [deriv_const_mul_field,
    deriv_sub_const,DX]
  unfold forcing
  unfold lap at E
  linear_combination 2*Real.sqrt a*(1+a)*E

theorem trace {a x y : ℝ} (ha : 0<a) (hb : radiusSq x y=1) :
    solution a x y=0 := by
  unfold solution translationX
  rw [hb]
  field_simp
  ring

theorem source_nonzero {a x : ℝ} (ha : 0<a) (hx : x≠0) : forcing a x 0≠0 := by
  unfold forcing potential radiusSq
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num)
    (Real.sqrt_pos.2 ha).ne')) (div_ne_zero (mul_ne_zero (by norm_num) ha.ne')
      (pow_ne_zero _ (by positivity)))) hx

theorem source_present_arbitrarily_near {a ρ : ℝ} (ha : 0<a) (hρ : 0<ρ) :
    ∃ x : ℝ, 0<x ∧ x<ρ ∧ forcing a x 0≠0 :=
  ⟨ρ/2,by positivity,by linarith,source_nonzero ha (by positivity)⟩

theorem core_value {a : ℝ} (ha : 0<a) :
    solution a (Real.sqrt a) 0=1-a := by
  unfold solution translationX radiusSq
  rw [Real.sq_sqrt ha.le]
  simp only [sq,zero_mul,add_zero]
  have S := Real.sq_sqrt ha.le
  field_simp
  nlinarith

theorem weighted_source_bound {a : ℝ} (ha : 0<a) (x y : ℝ) :
    PDELibNextR7.MovingProjection.sourceWeight a 0 ⟨x,y⟩ * |forcing a x y|≤16*a := by
  have Q : PDELibNextR7.MovingProjection.sqDist 0 ⟨x,y⟩=radiusSq x y := by
    simp only [PDELibNextR7.MovingProjection.sqDist,sub_zero,Complex.sq_norm,Complex.normSq_apply]
    simp [radiusSq,pow_two]
  have E := PDELibNextR7.MovingProjection.weighted_density ha 0 ⟨x,y⟩
  rw [Q] at E
  have hq : 0<a+radiusSq x y := by unfold radiusSq;positivity
  have hp : 0<potential a x y := by unfold potential;positivity
  have hs := Real.sq_sqrt hq.le
  have haS := Real.sq_sqrt ha.le
  have hsp : 0<Real.sqrt (a+radiusSq x y) := Real.sqrt_pos.2 hq
  have hx : |x|≤Real.sqrt (a+radiusSq x y) := by
    have A := sq_abs x
    have B : x^2≤radiusSq x y := by unfold radiusSq;nlinarith [sq_nonneg y]
    nlinarith [Real.sqrt_nonneg (a+radiusSq x y)]
  have X : |x|/Real.sqrt (a+radiusSq x y)≤1 := (div_le_one hsp).2 hx
  unfold forcing
  rw [abs_mul,abs_mul,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    abs_of_nonneg (Real.sqrt_nonneg a),abs_of_pos hp]
  calc
    _ = 2*Real.sqrt a*(PDELibNextR7.MovingProjection.sourceWeight a 0 ⟨x,y⟩ *
        (8*a/(a+radiusSq x y)^2))*|x| := by unfold potential;ring
    _ = 16*a*(|x|/Real.sqrt (a+radiusSq x y)) := by
      rw [E]
      field_simp
      nlinarith
    _ ≤ 16*a := by nlinarith

/-- A fixed-size response with O(a) weighted data. This detects why the actual
translation complement constraint cannot be dropped from a uniform inverse. -/
theorem small_source_large_response {a : ℝ} (ha : 0<a) (ha1 : a≤1/2) :
    radiusSq (Real.sqrt a) 0<1 ∧
    1/2≤|solution a (Real.sqrt a) 0| ∧
    (∀ x y, PDELibNextR7.MovingProjection.sourceWeight a 0 ⟨x,y⟩ * |forcing a x y|≤16*a) := by
  refine ⟨?_,?_,weighted_source_bound ha⟩
  · simp [radiusSq,Real.sq_sqrt ha.le]
    linarith
  · rw [core_value ha,abs_of_nonneg (by linarith)]
    linarith

end PDELibNextR8.DipoleSmoothSource
