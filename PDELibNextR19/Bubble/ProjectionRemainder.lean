import PDELibNextR19.Bubble.ProjectionRemainderData

/-!
# Centre derivative of the actual first projection coefficient and its remainder

Original private PDELib R19 proofs by OpenAI Codex /projection_r19. The
coefficient and its derivative are actual Perron extensions of rational boundary
data; a proved uniform Taylor estimate establishes the Fréchet derivative.
For positive squared scale, the centre derivative of the first-order projection
remainder is O(a²), uniformly on the whole closed domain and over separated
centres. This is centre-parameter information, not a Robin-Hessian theorem or
spatial/parameter mixed regularity. No assertion is made about continuity of the
older zero-default positive-scale family at a = 0. Inherited authorship and
personal research-use restrictions are retained.
-/
noncomputable section
open Set Real InnerProductSpace
namespace PDELibNextR19.ProjectionRemainder
open PDELibNextR7.MovingProjection
open PDELibNextR8
open PDELibNextR14 ProjectionJointData
open PDELibNextR18.ProjectionAsymptoticData
open PDELibNextR18.ProjectionAsymptotic
open PDELibNextR19.ProjectionRemainderData

def linearBoundary (D : Domain) {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (h : ℂ) : C(frontier D.region,ℝ) :=
  ⟨fun z => limitVariation ξ h z,
    continuousOn_iff_continuous_domRestrict.mp (limitVariation_continuous hd hsep h)⟩

def boundaryDerivative (D : Domain) {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) : ℂ →L[ℝ] C(frontier D.region,ℝ) :=
  LinearMap.mkContinuous
    { toFun := linearBoundary D hd hsep
      map_add' := by
        intro h k
        ext z
        change limitVariation ξ (h+k) z = limitVariation ξ h z+limitVariation ξ k z
        simp only [limitVariation,inner_add_right]
        ring
      map_smul' := by
        intro c h
        ext z
        change limitVariation ξ (c • h) z = c*limitVariation ξ h z
        simp only [limitVariation,inner_smul_right]
        ring }
    (4/d^3) (fun h => by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro z
      exact limitVariation_bound hd (hsep z z.property))

/-- Constructed Perron extension of the derivative boundary data, with coefficient 4. -/
def centerDerivative (D : Domain) {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) : ℂ →L[ℝ] C(closure D.region,ℝ) :=
  (HarmonicLift.operator D).comp (boundaryDerivative D hd hsep)

theorem centerDerivative_trace {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (h : ℂ) (z : frontier D.region) :
    centerDerivative D hd hsep h ⟨z,frontier_subset_closure z.property⟩ =
      4*inner ℝ (z-ξ) h/(sqDist ξ z)^2 :=
  HarmonicLift.extend_trace D (linearBoundary D hd hsep h) z

theorem norm_centerDerivative_le {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) :
    ‖centerDerivative D hd hsep‖≤4/d^3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  apply (HarmonicLift.norm_extend_le D _).trans
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  exact limitVariation_bound hd (hsep z z.property)

/-- A total centre family agreeing locally with the actual R18 coefficient.
The fallback is irrelevant near every separated centre. -/
def coefficientFamily (D : Domain) (ξ : ℂ) : C(closure D.region,ℝ) := by
  classical
  exact if hc : ContinuousOn (limitSlope ξ) (frontier D.region) then
    HarmonicLift.operator D
      ⟨fun z => limitSlope ξ z,continuousOn_iff_continuous_domRestrict.mp hc⟩
  else 0

theorem coefficientFamily_eq_limitFunction {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) :
    coefficientFamily D ξ=limitFunction D hd hsep := by
  simp only [coefficientFamily,dite_eq_left (limitSlope_continuous hd hsep)]
  rfl

/-- Supremum-norm quadratic Taylor remainder of the actual coefficient. -/
theorem coefficientFamily_remainder_bound {D : Domain} {d : ℝ} {ξ h : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (hh : ‖h‖≤d/8) :
    ‖coefficientFamily D (ξ+h)-coefficientFamily D ξ-centerDerivative D hd hsep h‖
      ≤(38/d^4)*‖h‖^2 := by
  rw [coefficientFamily_eq_limitFunction (by linarith : 0<d/2)
    (HarmonicCenter.separated_shift hd hsep hh),coefficientFamily_eq_limitFunction hd hsep]
  change ‖HarmonicLift.operator D _-HarmonicLift.operator D _-
    HarmonicLift.operator D _‖≤_
  rw [←map_sub,←map_sub]
  apply (HarmonicLift.norm_extend_le D _).trans
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖limitSlope (ξ+h) z-limitSlope ξ z-limitVariation ξ h z‖≤_
  rw [Real.norm_eq_abs]
  exact limitSlope_center_remainder hd (hsep z z.property) hh

/-- The named map is the actual Fréchet derivative, proved from boundary Taylor estimates. -/
theorem coefficientFamily_hasFDerivAt {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) :
    HasFDerivAt (coefficientFamily D) (centerDerivative D hd hsep) ξ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ : 0<min (d/8) (ε*d^4/38) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hδ] with h hh
  simp only [Metric.mem_ball,dist_zero_right] at hh
  have hsmall : ‖h‖≤d/8 := (lt_min_iff.mp hh).1.le
  have hεsmall := (lt_min_iff.mp hh).2
  change ‖coefficientFamily D (ξ+h)-coefficientFamily D ξ-centerDerivative D hd hsep h‖
    ≤ε*‖h‖
  apply (coefficientFamily_remainder_bound hd hsep hsmall).trans
  have hK : (38/d^4)*‖h‖≤ε := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0<d^4)).mpr
    linarith
  calc
    (38/d^4)*‖h‖^2=((38/d^4)*‖h‖)*‖h‖ := by ring
    _≤ε*‖h‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)

/-- Uniform quadratic remainder in operator norm for actual centre derivatives. -/
theorem centerDerivative_remainder_bound {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) :
    ‖PDELibNextR18.ProjectionAsymptotic.centerDerivative D ha ξ-
      HarmonicCenter.centerDerivative D hd hsep-a • centerDerivative D hd hsep‖
      ≤(4/d^5)*a^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  change ‖HarmonicLift.operator D (ProjectionJoint.boundaryDerivative D (p := (a,ξ)) ha (0,h))-
    HarmonicLift.operator D (HarmonicCenter.boundaryDerivative D hd hsep h)-
    a • HarmonicLift.operator D (boundaryDerivative D hd hsep h)‖≤_
  rw [←map_smul,←map_sub,←map_sub]
  apply (HarmonicLift.norm_extend_le D _).trans
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖variation (a,ξ) (0,h) z-HarmonicCenter.linearData ξ h z-a*limitVariation ξ h z‖≤_
  rw [Real.norm_eq_abs]
  exact centerVariation_remainder ha.le hd (hsep z z.property)

end PDELibNextR19.ProjectionRemainder
