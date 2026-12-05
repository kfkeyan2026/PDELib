import PDELibNextR14.Bubble.ProjectionJoint

/-!
# Joint derivative of the original general-domain projected bubble

Original private PDELib R14 proofs by OpenAI Codex, 2026. The function is exactly
the inherited zero-Dirichlet projected bubble. Its derivative combines the
actual core first variation and the constructed harmonic variation; the two
cancel exactly on the whole boundary. This is not a nonlinear solution branch
or a Robin-Hessian assertion. All inherited authors and private notices remain.
-/
noncomputable section
open Set Real Filter Topology InnerProductSpace
namespace PDELibNextR14.ProjectionJointDerivative
open PDELibNextR7.MovingProjection
open PDELibNextR8 HarmonicLift
open PDELibNextR13 ProjectionScaleDerivative
open PDELibNextR14 ProjectionJointData

/-- Joint derivative of the physical logarithmic boundary expression at any
fixed physical point, represented as an actual real continuous linear map. -/
def dataDerivative {p : ℝ × ℂ} (ha : 0<p.1) (z : ℂ) : (ℝ × ℂ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h => variation p h z
      map_add' := by
        intro h k
        simp only [variation,Prod.fst_add,Prod.snd_add,inner_add_right]
        ring
      map_smul' := by
        intro c h
        simp only [variation,Prod.smul_fst,Prod.smul_snd,inner_smul_right,smul_eq_mul,RingHom.id_apply]
        ring }
    (2*(1+2*‖z-p.2‖)/p.1) (fun h => by
      change ‖variation p h z‖≤(2*(1+2*‖z-p.2‖)/p.1)*‖h‖
      simpa only [Real.norm_eq_abs] using variation_bound ha (le_refl ‖z-p.2‖))

@[simp] theorem dataDerivative_apply {p : ℝ × ℂ} (ha : 0<p.1) (z : ℂ) (h : ℝ × ℂ) :
    dataDerivative ha z h=variation p h z := rfl

theorem data_hasFDerivAt {p : ℝ × ℂ} (ha : 0<p.1) (z : ℂ) :
    HasFDerivAt (fun q : ℝ × ℂ => ProjectionScale.data q.1 q.2 z) (dataDerivative ha z) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  let R := ‖z-p.2‖
  let C := remainderConstant p.1 R
  have hR : 0≤R := norm_nonneg _
  have hC : 0<C := by dsimp [C,remainderConstant]; positivity
  have hδ : 0<min 1 (min (p.1/(2*(2+2*R))) (ε/C)) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0:ℝ × ℂ) hδ] with h hh
  simp only [Metric.mem_ball,dist_zero_right] at hh
  have hh1 : ‖h‖≤1 := (hh.trans_le (min_le_left _ _)).le
  have hh2 : ‖h‖≤p.1/(2*(2+2*R)) :=
    ((hh.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)).le
  have hh3 : ‖h‖≤ε/C :=
    ((hh.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).le
  rw [Real.norm_eq_abs]
  apply (data_joint_remainder ha (le_refl ‖z-p.2‖) hh1 hh2).trans
  have HK : C*‖h‖≤ε := by
    have := (le_div_iff₀ hC).mp hh3
    nlinarith
  calc
    C*‖h‖^2 = (C*‖h‖)*‖h‖ := by ring
    _ ≤ ε*‖h‖ := mul_le_mul_of_nonneg_right HK (norm_nonneg _)

theorem core_hasFDerivAt {p : ℝ × ℂ} (ha : 0<p.1) (z : ℂ) :
    HasFDerivAt (fun q : ℝ × ℂ => core q.1 q.2 z) (-dataDerivative ha z) p := by
  convert (data_hasFDerivAt ha z).neg using 1
  ext q
  simp only [core,ProjectionScale.data,Pi.neg_apply]
  ring

theorem correction_hasFDerivAt {D : Domain} {p : ℝ × ℂ} (ha : 0<p.1)
    (z : closure D.region) :
    HasFDerivAt (fun q : ℝ × ℂ => ProjectionScale.correction D q.1 q.2 z)
      ((ContinuousMap.evalCLM ℝ z).comp (ProjectionJoint.derivativeMap D ha)) p := by
  have H := (ContinuousMap.evalCLM ℝ z).hasFDerivAt.comp p
    (ProjectionJoint.family_hasFDerivAt D ha)
  apply H.congr_of_eventuallyEq
  have hp : ∀ᶠ q : ℝ × ℂ in 𝓝 p, 0<q.1 :=
    (continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ha))
  filter_upwards [hp] with q hq
  exact (ProjectionJoint.family_apply D hq z).symm

/-- The actual joint derivative of the original projected bubble at a fixed
physical point of the closed domain. -/
def projectedDerivative (D : Domain) {p : ℝ × ℂ} (ha : 0<p.1)
    (z : closure D.region) : (ℝ × ℂ) →L[ℝ] ℝ :=
  -dataDerivative ha z+(ContinuousMap.evalCLM ℝ z).comp (ProjectionJoint.derivativeMap D ha)

theorem projectedDerivative_apply {D : Domain} {p : ℝ × ℂ} (ha : 0<p.1)
    (z : closure D.region) (h : ℝ × ℂ) :
    projectedDerivative D ha z h = -variation p h z+ProjectionJoint.derivative D p h z := by
  change -dataDerivative ha z h+ProjectionJoint.derivativeMap D ha h z=_
  rw [dataDerivative_apply,ProjectionJoint.derivativeMap_apply]

/-- Both squared-scale and centre may move, with the full actual projection
identified in a neighbourhood of the separated centre. -/
theorem projected_hasFDerivAt {D : Domain} {p : ℝ × ℂ} {d : ℝ}
    (ha : 0<p.1) (hd : 0<d) (hsep : Separated D d p.2)
    (z : closure D.region) :
    HasFDerivAt (fun q : ℝ × ℂ => projected D q.1 q.2 z)
      (projectedDerivative D ha z) p := by
  have H := (core_hasFDerivAt ha z).add (correction_hasFDerivAt ha z)
  apply H.congr_of_eventuallyEq
  have hp : ∀ᶠ q : ℝ × ℂ in 𝓝 p, 0<q.1 :=
    continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ha)
  filter_upwards [hp,Metric.ball_mem_nhds p (by positivity : 0<d/8)] with q hq hdist
  have hsmall : ‖q.2-p.2‖≤d/8 := by
    have HH : ‖(q-p).2‖≤‖q-p‖ := norm_snd_le (q-p)
    have hdist' : ‖q-p‖<d/8 := by simpa only [Metric.mem_ball,dist_eq_norm] using hdist
    exact HH.trans hdist'.le
  have hsepq : Separated D (d/2) q.2 := by
    simpa only [add_sub_cancel] using HarmonicCenter.separated_shift hd hsep hsmall
  exact projected_eq hq (by positivity : 0<d/2) hsepq z.property

/-- The joint derivative has exactly zero trace, including mixed directions. -/
theorem projectedDerivative_trace {D : Domain} {p h : ℝ × ℂ} (ha : 0<p.1)
    (z : frontier D.region) :
    projectedDerivative D ha ⟨z,frontier_subset_closure z.property⟩ h=0 := by
  rw [projectedDerivative_apply,ProjectionJoint.derivative_trace ha z.property]
  ring

end PDELibNextR14.ProjectionJointDerivative
