import PDELibNextR18.Bubble.ProjectionAsymptotic

/-!
# Actual centre variation of the first squared-scale projection coefficient

Original private PDELib R19 proofs by OpenAI Codex /projection_r19. The rational
identities concern actual boundary data. The first coefficient 2/|z-ξ|² has
centre variation 4⟪z-ξ,h⟫/|z-ξ|⁴; no derivative or Taylor bound is assumed.
Inherited authorship and personal research-use restrictions are retained.
-/
noncomputable section
open Set Real InnerProductSpace
namespace PDELibNextR19.ProjectionRemainderData
open PDELibNextR7.MovingProjection
open PDELibNextR8.HarmonicCenter
open PDELibNextR14.ProjectionJointData
open PDELibNextR18.ProjectionAsymptoticData

def limitVariation (ξ h z : ℂ) : ℝ :=
  4*inner ℝ (z-ξ) h/(sqDist ξ z)^2

theorem limitVariation_continuous {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (h : ℂ) :
    ContinuousOn (limitVariation ξ h) (frontier D.region) := by
  apply ContinuousOn.div
  · exact continuousOn_const.mul
      ((continuous_id.sub continuous_const).continuousOn.inner continuousOn_const)
  · exact (((continuous_id.sub continuous_const).norm.pow 2).pow 2).continuousOn
  · intro z hz
    exact pow_ne_zero 2 (distance_positive hd hsep hz).ne'

theorem limitVariation_bound {d : ℝ} {ξ h z : ℂ}
    (hd : 0<d) (hsep : d≤‖z-ξ‖) :
    |limitVariation ξ h z|≤(4/d^3)*‖h‖ := by
  have hr : 0<‖z-ξ‖ := hd.trans_le hsep
  have hb := abs_real_inner_le_norm (z-ξ) h
  unfold limitVariation sqDist
  rw [abs_div,abs_mul,show |(4:ℝ)|=4 by norm_num,
    abs_of_pos (by positivity : 0<(‖z-ξ‖^2)^2)]
  calc
    4*|inner ℝ (z-ξ) h|/(‖z-ξ‖^2)^2 ≤ 4*(‖z-ξ‖*‖h‖)/(‖z-ξ‖^2)^2 := by gcongr
    _ = 4*‖h‖/‖z-ξ‖^3 := by field_simp [hr.ne']
    _ ≤ 4*‖h‖/d^3 := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hd.le hsep 3)
    _ = _ := by ring

private theorem reciprocal_center_remainder {r t b : ℝ}
    (hr : 0<r) (ht : 0≤t) (htr : t≤r/8) (hb : |b|≤r*t) :
    |2/(r^2-2*b+t^2)-2/r^2-4*b/(r^2)^2|≤38*t^2/r^4 := by
  let k := -2*b+t^2
  have hk : |k|≤3*r*t := by
    calc
      _ ≤ |(-2:ℝ)*b|+|t^2| := abs_add_le _ _
      _ = 2*|b|+t^2 := by rw [abs_mul,abs_of_nonneg (sq_nonneg t)];norm_num
      _ ≤ 3*r*t := by
        have hrt : 0≤r-t := by linarith
        nlinarith only [hb,mul_nonneg ht hrt]
  have hk2 : k^2≤9*r^2*t^2 := by
    have H := (sq_le_sq₀ (abs_nonneg k) (by positivity : 0≤3*r*t)).mpr hk
    rw [sq_abs] at H
    nlinarith only [H]
  have hhalf : r^2/2≤r^2+k := by
    have H := (abs_le.mp hk).1
    nlinarith only [H,mul_le_mul_of_nonneg_left htr hr.le]
  have hs : 0<r^2+k := lt_of_lt_of_le (by positivity) hhalf
  have he : 2/(r^2+k)-2/r^2-4*b/(r^2)^2=
      2*k^2/(r^4*(r^2+k))-2*t^2/r^4 := by
    field_simp [hr.ne',hs.ne']
    dsimp only [k]
    ring
  have hp : 2*k^2/(r^4*(r^2+k))≤36*t^2/r^4 := by
    calc
      _ ≤ 2*(9*r^2*t^2)/(r^4*(r^2+k)) := by gcongr
      _ ≤ 2*(9*r^2*t^2)/(r^4*(r^2/2)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = _ := by field_simp [hr.ne']; ring
  rw [show r^2-2*b+t^2=r^2+k by dsimp only [k];ring,he]
  calc
    _ ≤ |2*k^2/(r^4*(r^2+k))|+|2*t^2/r^4| := abs_sub _ _
    _ = 2*k^2/(r^4*(r^2+k))+2*t^2/r^4 := by
      rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    _ ≤ 36*t^2/r^4+2*t^2/r^4 := add_le_add hp le_rfl
    _ = 38*t^2/r^4 := by ring

/-- A true quadratic Taylor estimate for the coefficient under centre motion. -/
theorem limitSlope_center_remainder {d : ℝ} {ξ h z : ℂ}
    (hd : 0<d) (hsep : d≤‖z-ξ‖) (hh : ‖h‖≤d/8) :
    |limitSlope (ξ+h) z-limitSlope ξ z-limitVariation ξ h z|≤(38/d^4)*‖h‖^2 := by
  have hr : 0<‖z-ξ‖ := hd.trans_le hsep
  have H := reciprocal_center_remainder hr (norm_nonneg h)
    (hh.trans (by gcongr : d/8≤‖z-ξ‖/8)) (abs_real_inner_le_norm (z-ξ) h)
  have hgeom : sqDist (ξ+h) z=‖z-ξ‖^2-2*inner ℝ (z-ξ) h+‖h‖^2 := by
    change ‖z-(ξ+h)‖^2=_
    rw [show z-(ξ+h)=(z-ξ)-h by abel,norm_sub_sq_real]
  unfold limitSlope limitVariation
  rw [hgeom]
  apply H.trans
  calc
    38*‖h‖^2/‖z-ξ‖^4≤38*‖h‖^2/d^4 := div_le_div_of_nonneg_left
      (by positivity) (by positivity) (pow_le_pow_left₀ hd.le hsep 4)
    _ = _ := by ring

/-- The first-order expansion remainder has a genuinely quadratic centre derivative. -/
theorem centerVariation_remainder {a d : ℝ} {ξ h z : ℂ}
    (ha : 0≤a) (hd : 0<d) (hsep : d≤‖z-ξ‖) :
    |variation (a,ξ) (0,h) z-linearData ξ h z-a*limitVariation ξ h z|
      ≤((4/d^5)*a^2)*‖h‖ := by
  let r := ‖z-ξ‖
  let b := inner ℝ (z-ξ) h
  have hr : 0<r := hd.trans_le hsep
  have hab : 0<a+r^2 := by positivity
  have hb : |b|≤r*‖h‖ := abs_real_inner_le_norm _ _
  have he : variation (a,ξ) (0,h) z-linearData ξ h z-a*limitVariation ξ h z=
      -(4*a^2*b/(r^4*(a+r^2))) := by
    change 2*(0-2*b)/(a+r^2)-(-4*b/r^2)-a*(4*b/(r^2)^2)=_
    field_simp [hr.ne',hab.ne']
    ring
  have hden : d^5≤r^3*(a+r^2) := by
    have H := pow_le_pow_left₀ hd.le hsep 5
    have ha' : 0≤r^3*a := mul_nonneg (by positivity) ha
    nlinarith
  rw [he,abs_neg,abs_div,abs_mul,abs_mul,
    show |(4:ℝ)|=4 by norm_num,abs_of_nonneg (sq_nonneg a),
    abs_of_pos (by positivity : 0<r^4*(a+r^2))]
  calc
    _ ≤ 4*a^2*(r*‖h‖)/(r^4*(a+r^2)) := by gcongr
    _ = 4*a^2*‖h‖/(r^3*(a+r^2)) := by field_simp [hr.ne']
    _ ≤ 4*a^2*‖h‖/d^5 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by ring

end PDELibNextR19.ProjectionRemainderData
