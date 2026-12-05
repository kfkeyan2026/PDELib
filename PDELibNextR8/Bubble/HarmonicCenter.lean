import PDELibNextR8.Bubble.HarmonicLift

/-!
# Uniform first-order centre expansion of the actual Perron correction

Original private PDELib proofs, 2026. The scalar logarithm remainder uses
mathlib's proved Taylor estimate. Linearity and the maximum principle are those
of the actual Perron extension. No centre derivative estimate is assumed.
-/
noncomputable section
open Set InnerProductSpace Real
namespace PDELibNextR8.HarmonicCenter
open PDELibNextR7.MovingProjection PDELib.Elliptic.DomainPerron

/-- The elementary logarithm estimate used for a genuinely quadratic remainder. -/
theorem log_remainder {u : ℝ} (hu : |u| ≤ 1/2) :
    |Real.log (1+u)-u| ≤ 2*u^2 := by
  have H := Real.abs_log_sub_add_sum_range_le
    (x := -u) (by simpa only [abs_neg] using hu.trans_lt (by norm_num : (1:ℝ)/2 < 1)) 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one,
    sub_neg_eq_add, abs_neg, Nat.reduceAdd] at H
  have hid : -u+Real.log (1+u) = Real.log (1+u)-u := by ring
  rw [hid] at H
  apply H.trans
  rw [sq_abs]
  apply (div_le_iff₀ (by linarith : 0<1-|u|)).mpr
  nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) (show 0≤1/2-|u| by linarith)]

private theorem quotient_bound {r t b : ℝ} (hr : 0<r) (ht : 0≤t)
    (htr : t≤r/8) (hb : |b|≤r*t) :
    |(-2*b+t^2)/r^2| ≤ 3*t/r := by
  rw [abs_div,abs_of_pos (sq_pos_of_pos hr)]
  apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
  have HH : |(-2:ℝ)*b+t^2| ≤ 2*|b|+t^2 := by
    calc
      _ ≤ |(-2:ℝ)*b|+|t^2| := abs_add_le _ _
      _ = _ := by rw [abs_mul,abs_of_nonneg (sq_nonneg t)];norm_num
  have hid : (3*t/r)*r^2=3*r*t := by field_simp
  rw [hid]
  have hrt : t≤r := by linarith
  nlinarith [mul_nonneg ht (sub_nonneg.mpr hrt)]

/-- First variation of the boundary logarithm under centre displacement. -/
def linearData (ξ h z : ℂ) : ℝ := -4*inner ℝ (z-ξ) h / sqDist ξ z

/-- The estimate holds for each actual boundary point and involves no derivative
or remainder hypothesis. The constant is independent of the domain diameter. -/
theorem regularData_center_remainder {d : ℝ} {ξ h z : ℂ}
    (hd : 0<d) (hsep : d≤‖z-ξ‖) (hh : ‖h‖≤d/8) :
    |regularData (ξ+h) z-regularData ξ z-linearData ξ h z|
      ≤ (38/d^2)*‖h‖^2 := by
  let r := ‖z-ξ‖
  let t := ‖h‖
  let b := inner ℝ (z-ξ) h
  let u := (-2*b+t^2)/r^2
  have hr : 0<r := hd.trans_le hsep
  have ht : 0≤t := norm_nonneg _
  have htr : t≤r/8 := hh.trans (by dsimp [r];gcongr)
  have hb : |b|≤r*t := by
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (z-ξ) h
  have hu := quotient_bound hr ht htr hb
  have huHalf : |u|≤1/2 := by
    apply hu.trans
    apply (div_le_iff₀ hr).mpr
    linarith
  have hsq : u^2 ≤ (3*t/r)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hu
  have hgeom : sqDist (ξ+h) z = r^2*(1+u) := by
    change ‖z-(ξ+h)‖^2 = _
    rw [show z-(ξ+h)=(z-ξ)-h by abel,norm_sub_sq_real]
    change r^2-2*b+t^2 = r^2*(1+u)
    dsimp only [u]
    field_simp [hr.ne']
    ring
  have hlog : Real.log (sqDist (ξ+h) z) = Real.log (r^2)+Real.log (1+u) := by
    rw [hgeom,Real.log_mul (sq_pos_of_pos hr).ne' (by have := (abs_le.mp huHalf).1; linarith)]
  have heq : regularData (ξ+h) z-regularData ξ z-linearData ξ h z =
      2*(Real.log (1+u)-u)+2*t^2/r^2 := by
    dsimp only [regularData,linearData]
    rw [hlog]
    change 2*(Real.log (r^2)+Real.log (1+u))-2*Real.log (r^2)-(-4*b/r^2) = _
    dsimp [u]
    ring
  rw [heq]
  have hremainder := log_remainder huHalf
  have H : |2*(Real.log (1+u)-u)+2*t^2/r^2| ≤ 38*t^2/r^2 := by
    calc
      _ ≤ |2*(Real.log (1+u)-u)|+|2*t^2/r^2| := abs_add_le _ _
      _ = 2*|Real.log (1+u)-u|+2*t^2/r^2 := by
        rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*t^2/r^2)];norm_num
      _ ≤ 4*u^2+2*t^2/r^2 := by linarith
      _ ≤ 38*t^2/r^2 := by
        have hid : (3*t/r)^2 = 9*t^2/r^2 := by ring
        rw [hid] at hsq
        calc
          _ ≤ 4*(9*t^2/r^2)+2*t^2/r^2 := by gcongr
          _ = _ := by ring
  apply H.trans
  have hrd : d^2≤r^2 := (sq_le_sq₀ hd.le hr.le).mpr hsep
  calc
    38*t^2/r^2 ≤ 38*t^2/d^2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hd) hrd
    _ = (38/d^2)*‖h‖^2 := by dsimp [t];ring

theorem linearData_continuous {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (h : ℂ) :
    ContinuousOn (linearData ξ h) (frontier D.region) := by
  apply ContinuousOn.div
  · apply continuousOn_const.mul
    exact (continuous_id.sub continuous_const).continuousOn.inner continuousOn_const
  · exact ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
  · intro z hz
    exact (distance_positive hd hsep hz).ne'

theorem separated_shift {D : Domain} {d : ℝ} {ξ h : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (hh : ‖h‖≤d/8) :
    Separated D (d/2) (ξ+h) := by
  intro z hz
  have H := norm_sub_le (z-(ξ+h)) (-h)
  rw [show (z-(ξ+h))-(-h)=z-ξ by abel, norm_neg] at H
  have := hsep z hz
  linarith

/-- The constructed harmonic first variation, not a formal derivative symbol. -/
def linearLift (D : Domain) (ξ h : ℂ) := lift D (linearData ξ h)

/-- Uniform quadratic expansion on the full closed domain of the actual regular
Perron correction. It strengthens the earlier centre Lipschitz information. -/
theorem regularLift_center_remainder {D : Domain} {d : ℝ} {ξ h : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (hh : ‖h‖≤d/8) :
    ∀ z ∈ closure D.region,
      |regularLift D (ξ+h) z-regularLift D ξ z-linearLift D ξ h z|
        ≤ (38/d^2)*‖h‖^2 := by
  have hg := regularData_continuous hd hsep
  have hG := regularData_continuous (by linarith : 0<d/2) (separated_shift hd hsep hh)
  have hl := linearData_continuous hd hsep h
  have specG := lift_spec D hg
  have specL := lift_spec D hl
  have he := envelope_eq D.isOpen D.compact (specG.1.add specL.1)
    (g := regularData ξ+linearData ξ h) (fun z hz => by
      simp only [Pi.add_apply,specG.2 hz,specL.2 hz])
  have H := lift_stability D hG (hg.add hl)
    (C := (38/d^2)*‖h‖^2) (fun z hz => by
      simpa only [Pi.add_apply,sub_add_eq_sub_sub] using
        regularData_center_remainder hd (hsep z hz) hh)
  intro z hz
  have hzH := H z hz
  change |regularLift D (ξ+h) z-lift D (regularData ξ+linearData ξ h) z| ≤ _ at hzH
  change EqOn (lift D (regularData ξ+linearData ξ h)) _ _ at he
  rw [he hz] at hzH
  simpa only [Pi.add_apply,sub_add_eq_sub_sub,regularLift,linearLift] using hzH

theorem linearData_bound {d : ℝ} {ξ h z : ℂ}
    (hd : 0<d) (hsep : d≤‖z-ξ‖) :
    |linearData ξ h z| ≤ (4/d)*‖h‖ := by
  have hr : 0<‖z-ξ‖ := hd.trans_le hsep
  have hb : |inner ℝ (z-ξ) h| ≤ ‖z-ξ‖*‖h‖ := by
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (z-ξ) h
  unfold linearData sqDist
  rw [abs_div,abs_mul,abs_of_pos (sq_pos_of_pos hr)]
  rw [show |(-4:ℝ)|=4 by norm_num]
  calc
    4*|inner ℝ (z-ξ) h|/‖z-ξ‖^2 ≤ 4*(‖z-ξ‖*‖h‖)/‖z-ξ‖^2 := by gcongr
    _ = 4*‖h‖/‖z-ξ‖ := by field_simp
    _ ≤ 4*‖h‖/d := div_le_div_of_nonneg_left (by positivity) hd hsep
    _ = _ := by ring

/-- Actual continuous boundary first variation. -/
def linearBoundary (D : Domain) {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (h : ℂ) : C(frontier D.region, ℝ) where
  toFun z := linearData ξ h z
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp
    (linearData_continuous hd hsep h)

/-- The boundary derivative is linear in the centre displacement and bounded
uniformly over the separated centre set. -/
def boundaryDerivative (D : Domain) {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) : ℂ →L[ℝ] C(frontier D.region, ℝ) :=
  LinearMap.mkContinuous
    { toFun := linearBoundary D hd hsep
      map_add' := by
        intro h k
        ext z
        change linearData ξ (h+k) z = linearData ξ h z+linearData ξ k z
        simp only [linearData,inner_add_right]
        ring
      map_smul' := by
        intro c h
        ext z
        change linearData ξ (c • h) z = c*linearData ξ h z
        simp only [linearData,inner_smul_right]
        ring }
    (4/d) (fun h => by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro z
      exact linearData_bound hd (hsep z z.property))

/-- Uniformly bounded harmonic derivative into continuous closed-domain functions. -/
def centerDerivative (D : Domain) {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) : ℂ →L[ℝ] C(closure D.region, ℝ) :=
  (HarmonicLift.operator D).comp (boundaryDerivative D hd hsep)

theorem centerDerivative_apply {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (h : ℂ) (z : closure D.region) :
    centerDerivative D hd hsep h z = linearLift D ξ h z := by
  have spec := lift_spec D (linearData_continuous hd hsep h)
  have he := envelope_eq D.isOpen D.compact spec.1
    (g := HarmonicLift.boundaryData D (linearBoundary D hd hsep h)) (fun x hx => by
      rw [spec.2 hx]
      exact (HarmonicLift.boundaryData_apply D (linearBoundary D hd hsep h) ⟨x,hx⟩).symm)
  exact he z.property

theorem norm_centerDerivative_le {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) :
    ‖centerDerivative D hd hsep‖ ≤ 4/d := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  apply (HarmonicLift.norm_extend_le D _).trans
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  exact linearData_bound hd (hsep z z.property)

/-- A classical first derivative at each physical point, obtained from the
uniform quadratic estimate. It is the same bounded harmonic derivative at every
point, rather than separate pointwise choices. -/
theorem regularLift_hasFDerivAt {D : Domain} {d : ℝ} {ξ z : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (hz : z ∈ closure D.region) :
    HasFDerivAt (fun η => regularLift D η z)
      ((ContinuousMap.evalCLM ℝ ⟨z,hz⟩).comp (centerDerivative D hd hsep)) ξ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ : 0 < min (d/8) (ε*d^2/38) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with h hh
  simp only [Metric.mem_ball,dist_zero_right] at hh
  have hsmall : ‖h‖≤d/8 := (hh.trans_le (min_le_left _ _)).le
  have hεsmall : ‖h‖≤ε*d^2/38 := (hh.trans_le (min_le_right _ _)).le
  have H := regularLift_center_remainder hd hsep hsmall z hz
  change ‖regularLift D (ξ+h) z-regularLift D ξ z-
    centerDerivative D hd hsep h ⟨z,hz⟩‖ ≤ ε*‖h‖
  rw [centerDerivative_apply,Real.norm_eq_abs]
  apply H.trans
  have hK : (38/d^2)*‖h‖ ≤ ε := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
    have hrewrite : 38*‖h‖ ≤ ε*d^2 := by linarith
    exact hrewrite
  calc
    (38/d^2)*‖h‖^2 = ((38/d^2)*‖h‖)*‖h‖ := by ring
    _ ≤ ε*‖h‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)

/-- A total continuous-function-valued family. At every separated centre it is
exactly the actual Perron correction. The harmless zero choice at centres where
the boundary logarithm is not continuous is never used in the derivative proof. -/
def regularFunction (D : Domain) (ξ : ℂ) : C(closure D.region, ℝ) := by
  classical
  exact if hc : ContinuousOn (regularData ξ) (frontier D.region) then
    HarmonicLift.extend D
      ⟨fun z => regularData ξ z, continuousOn_iff_continuous_domRestrict.mp hc⟩
    else 0

theorem regularFunction_apply {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (z : closure D.region) :
    regularFunction D ξ z = regularLift D ξ z := by
  have hc := regularData_continuous hd hsep
  simp only [regularFunction,dite_eq_left hc]
  have spec := lift_spec D hc
  let g : C(frontier D.region, ℝ) :=
    ⟨fun x => regularData ξ x, continuousOn_iff_continuous_domRestrict.mp hc⟩
  have he := envelope_eq D.isOpen D.compact spec.1
    (g := HarmonicLift.boundaryData D g) (fun x hx => by
      rw [spec.2 hx]
      exact (HarmonicLift.boundaryData_apply D g ⟨x,hx⟩).symm)
  exact he z.property

/-- Genuine Frechet differentiability of the harmonic correction in the UNIFORM
norm over the entire closed domain. No differentiation/extension commutation is
postulated: the proof uses the boundary Taylor bound and maximum principle. -/
theorem regularFunction_hasFDerivAt {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) :
    HasFDerivAt (regularFunction D) (centerDerivative D hd hsep) ξ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ : 0 < min (d/8) (ε*d^2/38) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with h hh
  simp only [Metric.mem_ball,dist_zero_right] at hh
  have hsmall : ‖h‖≤d/8 := (hh.trans_le (min_le_left _ _)).le
  have hεsmall : ‖h‖≤ε*d^2/38 := (hh.trans_le (min_le_right _ _)).le
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖regularFunction D (ξ+h) z-regularFunction D ξ z-
    centerDerivative D hd hsep h z‖ ≤ ε*‖h‖
  rw [regularFunction_apply (by linarith : 0<d/2) (separated_shift hd hsep hsmall),
    regularFunction_apply hd hsep,centerDerivative_apply,Real.norm_eq_abs]
  apply (regularLift_center_remainder hd hsep hsmall z z.property).trans
  have hK : (38/d^2)*‖h‖ ≤ ε := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
    linarith
  calc
    (38/d^2)*‖h‖^2 = ((38/d^2)*‖h‖)*‖h‖ := by ring
    _ ≤ ε*‖h‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)

end PDELibNextR8.HarmonicCenter
