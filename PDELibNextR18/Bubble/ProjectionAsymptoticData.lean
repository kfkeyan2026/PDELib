import PDELibNextR14.Bubble.ProjectionJoint

/-!
# Boundary estimates at vanishing squared bubble scale

Original private PDELib R18 proofs by OpenAI Codex, 2026. The estimates concern
the actual logarithmic boundary data and its actual first variations, with
constants depending on geometric separation rather than inverse bubble scale.
We reuse the proved logarithm remainder and retain all inherited attribution.
This file does not claim differentiability at zero of the older zero-default
Banach-valued family.
-/
noncomputable section
open Set Real InnerProductSpace
namespace PDELibNextR18.ProjectionAsymptoticData
open PDELibNextR7.MovingProjection
open PDELibNextR8.HarmonicCenter
open PDELibNextR13.ProjectionScale
open PDELibNextR14.ProjectionJointData

/-- Actual coefficient of the first squared-scale boundary correction. -/
def limitSlope (ξ z : ℂ) : ℝ := 2 / sqDist ξ z

theorem limitSlope_continuous {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0 < d) (hsep : Separated D d ξ) :
    ContinuousOn (limitSlope ξ) (frontier D.region) := by
  apply continuousOn_const.div
  · exact ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
  · intro z hz
    exact (distance_positive hd hsep hz).ne'

/-- A genuine second-order estimate uniform down to zero scale. -/
theorem defectData_remainder {a d : ℝ} {ξ z : ℂ}
    (ha : 0 ≤ a) (hd : 0 < d) (hsmall : a ≤ d^2/2) (hsep : d ≤ ‖z-ξ‖) :
    |defectData a ξ z - a * limitSlope ξ z| ≤ (4/d^4)*a^2 := by
  let b := sqDist ξ z
  have hb : 0 < b := sq_pos_of_pos (hd.trans_le hsep)
  have hdb : d^2 ≤ b := (sq_le_sq₀ hd.le (norm_nonneg _)).mpr hsep
  have hu : |a/b| ≤ 1/2 := by
    rw [abs_of_nonneg (div_nonneg ha hb.le)]
    exact (div_le_iff₀ hb).mpr (by linarith)
  have hh := log_remainder hu
  have he : defectData a ξ z - a*limitSlope ξ z = 2*(Real.log (1+a/b)-a/b) := by
    dsimp [defectData,limitSlope,b]
    ring
  rw [he,abs_mul,show |(2:ℝ)|=2 by norm_num]
  calc
    2*|Real.log (1+a/b)-a/b| ≤ 4*(a/b)^2 := by linarith
    _ = 4*a^2/b^2 := by ring
    _ ≤ 4*a^2/(d^2)^2 := div_le_div_of_nonneg_left (by positivity)
      (sq_pos_of_pos (sq_pos_of_pos hd)) ((sq_le_sq₀ (sq_nonneg d) hb.le).mpr hdb)
    _ = (4/d^4)*a^2 := by ring

/-- The actual scale slope converges to its finite geometric limit. -/
theorem slope_sub_limit_bound {a d : ℝ} {ξ z : ℂ}
    (ha : 0 ≤ a) (hd : 0 < d) (hsep : d ≤ ‖z-ξ‖) :
    |slope a ξ z - limitSlope ξ z| ≤ (2/d^4)*a := by
  let b := sqDist ξ z
  have hb : 0 < b := sq_pos_of_pos (hd.trans_le hsep)
  have hab : 0 < a+b := by positivity
  have hdb : d^2 ≤ b := (sq_le_sq₀ hd.le (norm_nonneg _)).mpr hsep
  have he : slope a ξ z-limitSlope ξ z = -(2*a/(b*(a+b))) := by
    change 2/(a+b)-2/b = -(2*a/(b*(a+b)))
    field_simp [hb.ne',hab.ne']; ring
  have hden : d^4 ≤ b*(a+b) := by
    have hsq : (d^2)^2 ≤ b^2 := (sq_le_sq₀ (sq_nonneg d) hb.le).mpr hdb
    nlinarith [mul_nonneg hb.le ha]
  rw [he,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*a/(b*(a+b)))]
  calc
    2*a/(b*(a+b)) ≤ 2*a/d^4 := div_le_div_of_nonneg_left (by positivity)
      (by positivity) hden
    _ = (2/d^4)*a := by ring

/-- Centre first variations have an actual O(a) difference, uniformly in ξ. -/
theorem centerVariation_sub_bound {a d : ℝ} {ξ h z : ℂ}
    (ha : 0 ≤ a) (hd : 0 < d) (hsep : d ≤ ‖z-ξ‖) :
    |variation (a,ξ) (0,h) z - linearData ξ h z| ≤ ((4/d^3)*a)*‖h‖ := by
  let r := ‖z-ξ‖
  let b := inner ℝ (z-ξ) h
  have hr : 0 < r := hd.trans_le hsep
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hab : 0 < a+r^2 := by positivity
  have hb : |b| ≤ r*‖h‖ := abs_real_inner_le_norm _ _
  have he : variation (a,ξ) (0,h) z-linearData ξ h z =
      4*a*b/(r^2*(a+r^2)) := by
    change 2*(0-2*b)/(a+r^2)-(-4*b/r^2) = 4*a*b/(r^2*(a+r^2))
    field_simp [hr2.ne',hab.ne']; ring
  have hden : d^3 ≤ r*(a+r^2) := by
    have hp : d^3 ≤ r^3 := pow_le_pow_left₀ hd.le hsep 3
    nlinarith [mul_nonneg hr.le ha]
  rw [he,abs_div,abs_of_pos (by positivity : 0 < r^2*(a+r^2)),
    abs_mul,abs_mul,show |(4:ℝ)|=4 by norm_num,abs_of_nonneg ha]
  calc
    4*a*|b|/(r^2*(a+r^2)) ≤ 4*a*(r*‖h‖)/(r^2*(a+r^2)) := by gcongr
    _ = 4*a*‖h‖/(r*(a+r^2)) := by field_simp
    _ ≤ 4*a*‖h‖/d^3 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = ((4/d^3)*a)*‖h‖ := by ring

end PDELibNextR18.ProjectionAsymptoticData
