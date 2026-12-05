import PDELibNextR14.Bubble.ProjectionJointData

/-!
# Actual uniform joint derivative of the Perron bubble correction

Original private PDELib R14 proofs by OpenAI Codex, 2026. The derivative is the
constructed Perron extension of the explicit boundary first variation. The
joint quadratic estimate and maximum principle prove differentiability in the
uniform norm of the entire closed domain, not only pointwise differentiability.
Inherited mathematical-library authors and private scope remain in force.
-/
noncomputable section
open Set Real Filter Topology InnerProductSpace
namespace PDELibNextR14.ProjectionJoint
open PDELibNextR7.MovingProjection
open PDELibNextR8 HarmonicLift
open PDELibNextR13 ProjectionScale
open PDELibNextR14.ProjectionJointData
open PDELib.Elliptic.DomainPerron

/-- Continuous boundary position relative to a fixed centre. -/
def boundaryPosition (D : Domain) (ξ : ℂ) : C(frontier D.region,ℂ) :=
  ⟨fun z => z.1-ξ, continuous_subtype_val.sub continuous_const⟩

def radiusBound (D : Domain) (ξ : ℂ) : ℝ := ‖boundaryPosition D ξ‖

theorem radiusBound_nonneg (D : Domain) (ξ : ℂ) : 0≤radiusBound D ξ := norm_nonneg _

theorem distance_le_radiusBound (D : Domain) (ξ : ℂ) (z : frontier D.region) :
    ‖z.1-ξ‖≤radiusBound D ξ := (boundaryPosition D ξ).norm_coe_le_norm z

/-- Actual joint variation as continuous boundary data. -/
def boundaryVariation (D : Domain) {p : ℝ × ℂ} (ha : 0<p.1) (h : ℝ × ℂ) :
    C(frontier D.region,ℝ) :=
  ⟨fun z => variation p h z, (variation_continuous ha h).comp continuous_subtype_val⟩

def boundaryDerivative (D : Domain) {p : ℝ × ℂ} (ha : 0<p.1) :
    (ℝ × ℂ) →L[ℝ] C(frontier D.region,ℝ) :=
  LinearMap.mkContinuous
    { toFun := boundaryVariation D ha
      map_add' := by
        intro h k
        ext z
        change variation p (h+k) z=variation p h z+variation p k z
        simp only [variation,Prod.fst_add,Prod.snd_add,inner_add_right]
        ring
      map_smul' := by
        intro c h
        ext z
        change variation p (c • h) z=c*variation p h z
        simp only [variation,Prod.smul_fst,Prod.smul_snd,inner_smul_right,smul_eq_mul]
        ring }
    (2*(1+2*radiusBound D p.2)/p.1) (fun h => by
      apply (ContinuousMap.norm_le _ (by have := radiusBound_nonneg D p.2; positivity)).mpr
      intro z
      exact variation_bound ha (distance_le_radiusBound D p.2 z))

/-- The actual harmonic first variation, including both parameter directions. -/
def derivative (D : Domain) (p h : ℝ × ℂ) := lift D (variation p h)

def derivativeMap (D : Domain) {p : ℝ × ℂ} (ha : 0<p.1) :
    (ℝ × ℂ) →L[ℝ] C(closure D.region,ℝ) :=
  (operator D).comp (boundaryDerivative D ha)

theorem derivativeMap_apply {D : Domain} {p : ℝ × ℂ} (ha : 0<p.1)
    (h : ℝ × ℂ) (z : closure D.region) :
    derivativeMap D ha h z=derivative D p h z := by
  have hs := lift_spec D (variation_continuous ha h).continuousOn
  apply (envelope_eq D.isOpen D.compact hs.1 (fun x hx => ?_)) z.property
  rw [hs.2 hx]
  simp only [boundaryData,dite_eq_left hx]
  rfl

theorem norm_derivativeMap_le {D : Domain} {p : ℝ × ℂ} (ha : 0<p.1) :
    ‖derivativeMap D ha‖≤2*(1+2*radiusBound D p.2)/p.1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by have := radiusBound_nonneg D p.2; positivity)
  intro h
  apply (norm_extend_le D _).trans
  apply (ContinuousMap.norm_le _ (by have := radiusBound_nonneg D p.2; positivity)).mpr
  intro z
  exact variation_bound ha (distance_le_radiusBound D p.2 z)

/-- The same total family already used for the actual positive-scale correction. -/
def family (D : Domain) (p : ℝ × ℂ) : C(closure D.region,ℝ) :=
  ProjectionScale.family D p.2 p.1

theorem family_apply (D : Domain) {p : ℝ × ℂ} (ha : 0<p.1)
    (z : closure D.region) : family D p z=correction D p.1 p.2 z :=
  ProjectionScale.family_apply D p.2 ha z

theorem scale_shift_pos {p h : ℝ × ℂ} {R : ℝ} (ha : 0<p.1) (hR : 0≤R)
    (hh : ‖h‖≤p.1/(2*(2+2*R))) : 0<p.1+h.1 := by
  have h1 : |h.1|≤‖h‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le h
  have hK : 0<2*(2+2*R) := by positivity
  have H := (le_div_iff₀ hK).mp hh
  have ht : ‖h‖≤p.1/4 := by nlinarith [norm_nonneg h]
  have := (abs_le.mp h1).1
  linarith

/-- Actual harmonic joint quadratic expansion on the whole closed domain. -/
theorem correction_joint_remainder {D : Domain} {p h : ℝ × ℂ}
    (ha : 0<p.1) (hh1 : ‖h‖≤1)
    (hh2 : ‖h‖≤p.1/(2*(2+2*radiusBound D p.2))) :
    ∀ z∈closure D.region,
      |correction D (p.1+h.1) (p.2+h.2) z-correction D p.1 p.2 z-derivative D p h z|
        ≤ remainderConstant p.1 (radiusBound D p.2)*‖h‖^2 := by
  have hah := scale_shift_pos ha (radiusBound_nonneg D p.2) hh2
  have hg := (data_continuous ha p.2).continuousOn (s:=frontier D.region)
  have hv := (variation_continuous ha h).continuousOn (s:=frontier D.region)
  have he := envelope_eq D.isOpen D.compact ((lift_spec D hg).1.add (lift_spec D hv).1)
    (g:=fun z => data p.1 p.2 z+variation p h z) (fun z hz => by
      simp only [Pi.add_apply,(lift_spec D hg).2 hz,(lift_spec D hv).2 hz])
  have H := lift_stability D (h:=fun z => data p.1 p.2 z+variation p h z)
    (data_continuous hah (p.2+h.2)).continuousOn (hg.add hv)
    (C:=remainderConstant p.1 (radiusBound D p.2)*‖h‖^2)
    (fun z hz => by simpa only [sub_add_eq_sub_sub] using
      data_joint_remainder ha (distance_le_radiusBound D p.2 ⟨z,hz⟩) hh1 hh2)
  intro z hz
  have HZ := H z hz
  change EqOn (lift D (fun z => data p.1 p.2 z+variation p h z)) _ _ at he
  rw [he hz] at HZ
  simpa only [correction,derivative,Pi.add_apply,sub_add_eq_sub_sub] using HZ

/-- Joint Fréchet differentiability of the actual harmonic correction, in the
closed-domain uniform norm. Both parameters may vary simultaneously. -/
theorem family_hasFDerivAt (D : Domain) {p : ℝ × ℂ} (ha : 0<p.1) :
    HasFDerivAt (family D) (derivativeMap D ha) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  let R := radiusBound D p.2
  let C := remainderConstant p.1 R
  have hR : 0≤R := radiusBound_nonneg D p.2
  have hC : 0<C := by dsimp [C,remainderConstant]; positivity
  have hδ : 0<min 1 (min (p.1/(2*(2+2*R))) (ε/C)) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0:ℝ × ℂ) hδ] with h hh
  simp only [Metric.mem_ball,dist_zero_right] at hh
  have hh1 : ‖h‖≤1 := (hh.trans_le (min_le_left _ _)).le
  have hh2 : ‖h‖≤p.1/(2*(2+2*R)) :=
    ((hh.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)).le
  have hh3 : ‖h‖≤ε/C :=
    ((hh.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).le
  have hah := scale_shift_pos ha hR hh2
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖family D (p+h) z-family D p z-derivativeMap D ha h z‖≤ε*‖h‖
  rw [family_apply D hah,family_apply D ha,derivativeMap_apply,Real.norm_eq_abs]
  apply (correction_joint_remainder ha hh1 hh2 z z.property).trans
  have HK : C*‖h‖≤ε := by
    have := (le_div_iff₀ hC).mp hh3
    nlinarith
  calc
    C*‖h‖^2 = (C*‖h‖)*‖h‖ := by ring
    _ ≤ ε*‖h‖ := mul_le_mul_of_nonneg_right HK (norm_nonneg _)

/-- The constructed joint derivative retains its true boundary value. -/
theorem derivative_trace {D : Domain} {p h : ℝ × ℂ} (ha : 0<p.1)
    {z : ℂ} (hz : z∈frontier D.region) : derivative D p h z=variation p h z :=
  (lift_spec D (variation_continuous ha h).continuousOn).2 hz

end PDELibNextR14.ProjectionJoint
