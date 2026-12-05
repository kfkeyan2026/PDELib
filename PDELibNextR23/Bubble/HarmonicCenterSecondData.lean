import PDELibNextR9.Bubble.HarmonicCenterC1

/-!
# Actual second centre variation of the boundary logarithm

Original private PDELib R23 proofs, 2026, by OpenAI Codex /robin_plan_r23.
The second variation and its uniform quadratic derivative remainder are
computed from the actual complex quotient defining the first variation.
Only geometric separation is assumed. No derivative, Hessian or remainder
estimate is supplied as a hypothesis. Inherited Mathlib and PDELib authorship
and personal research-use restrictions remain applicable.
-/
noncomputable section
open Set Real
namespace PDELibNextR23.HarmonicCenterSecondData
open PDELibNextR7.MovingProjection
open PDELibNextR8.HarmonicCenter
open PDELibNextR9.HarmonicCenterC1

/-- Centre increment first, variation direction second. -/
def secondData (ξ k h z : ℂ) : ℝ := -4*(h*k/(z-ξ)^2).re

theorem secondData_symmetric (ξ k h z : ℂ) :
    secondData ξ k h z=secondData ξ h k z := by
  simp only [secondData,mul_comm]

theorem secondData_continuous {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (k h : ℂ) :
    ContinuousOn (secondData ξ k h) (frontier D.region) := by
  have H : ContinuousOn (fun z : ℂ => h*k/(z-ξ)^2) (frontier D.region) := by
    have Hden : Continuous (fun z : ℂ => (z-ξ)^2) := by fun_prop
    exact (continuousOn_const (c := h*k)).div Hden.continuousOn
      (fun z hz => pow_ne_zero 2 (norm_pos_iff.mp (hd.trans_le (hsep z hz))))
  exact (continuousOn_const (c := (-4:ℝ))).mul (Complex.continuous_re.comp_continuousOn H)

theorem secondData_bound {d : ℝ} {ξ k h z : ℂ}
    (hd : 0<d) (hsep : d≤‖z-ξ‖) :
    |secondData ξ k h z|≤(4/d^2)*‖k‖*‖h‖ := by
  have hs : d^2≤‖z-ξ‖^2 := (sq_le_sq₀ hd.le (norm_nonneg _)).mpr hsep
  calc
    |secondData ξ k h z|=4*|(h*k/(z-ξ)^2).re| := by
      rw [secondData,abs_mul];norm_num
    _≤4*‖h*k/(z-ξ)^2‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _=4*‖h‖*‖k‖/‖z-ξ‖^2 := by rw [norm_div,norm_mul,norm_pow];ring
    _≤4*‖h‖*‖k‖/d^2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hd) hs
    _=(4/d^2)*‖k‖*‖h‖ := by ring

/-- Exact algebraic Taylor remainder, not an assumed analytic expansion. -/
theorem quotient_remainder {q k h : ℂ} (hq : q≠0) (hqk : q-k≠0) :
    h/(q-k)-h/q-h*k/q^2=h*k^2/(q^2*(q-k)) := by
  field_simp
  ring

/-- A genuine quadratic remainder for the actual first boundary derivative. -/
theorem linearData_second_remainder {d : ℝ} {ξ k h z : ℂ}
    (hd : 0<d) (hsep : d≤‖z-ξ‖) (hk : ‖k‖≤d/2) :
    |linearData (ξ+k) h z-linearData ξ h z-secondData ξ k h z|
      ≤(8/d^3)*‖k‖^2*‖h‖ := by
  have hq : z-ξ≠0 := norm_pos_iff.mp (hd.trans_le hsep)
  have htri := norm_sub_le (z-ξ-k) (-k)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at htri
  have hdist : d/2≤‖z-ξ-k‖ := by linarith
  have hqk : z-ξ-k≠0 := norm_pos_iff.mp ((by linarith : 0<d/2).trans_le hdist)
  have hden : d^3/2≤‖z-ξ‖^2*‖z-ξ-k‖ := by
    have hs : d^2≤‖z-ξ‖^2 := (sq_le_sq₀ hd.le (norm_nonneg _)).mpr hsep
    calc
      d^3/2=d^2*(d/2) := by ring
      _≤‖z-ξ‖^2*‖z-ξ-k‖ := mul_le_mul hs hdist (by positivity) (sq_nonneg _)
  have he : linearData (ξ+k) h z-linearData ξ h z-secondData ξ k h z=
      -4*(h/(z-ξ-k)-h/(z-ξ)-h*k/(z-ξ)^2).re := by
    rw [linearData_eq_re_div,linearData_eq_re_div,secondData]
    simp only [show z-(ξ+k)=z-ξ-k by ring,Complex.sub_re]
    ring
  rw [he,quotient_remainder hq hqk,abs_mul,show |(-4:ℝ)|=4 by norm_num]
  calc
    4*|(h*k^2/((z-ξ)^2*(z-ξ-k))).re|
        ≤4*‖h*k^2/((z-ξ)^2*(z-ξ-k))‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _=4*‖h‖*‖k‖^2/(‖z-ξ‖^2*‖z-ξ-k‖) := by
      rw [norm_div,norm_mul,norm_mul,norm_pow,norm_pow];ring
    _≤4*‖h‖*‖k‖^2/(d^3/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _=(8/d^3)*‖k‖^2*‖h‖ := by ring

end PDELibNextR23.HarmonicCenterSecondData
