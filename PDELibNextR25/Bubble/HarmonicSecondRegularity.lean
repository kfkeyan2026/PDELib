import PDELibNextR25.Bubble.HarmonicSpatialSecond

/-!
# True second-spatial and mixed regularity of the Perron centre family

Original private PDELib R25 proofs by OpenAI Codex /diagonal_r25.
The actual bounded second-gradient evaluator is applied to the already proved
Banach-valued C² centre family. Uniform second-gradient bounds and fixed-field
spatial C² regularity then give true continuity of the moving spatial Hessian.
These are actual derivative blocks. The full moving-diagonal Hessian still
requires differentiation of both parts of its first derivative and is not
asserted here. Preserve inherited authorship and personal research scope.
-/
noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace PDELibNextR25.HarmonicSecondRegularity
open PDELibNextR7.MovingProjection
open PDELibNextR8 HarmonicLift HarmonicCenter
open PDELibNextR9.HarmonicCenterC1
open PDELibNextR23.HarmonicCenterC2
open HarmonicSpatialSecond HarmonicDiagonalC1

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := inferInstance
local instance : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := inferInstance

/-- The genuine second derivative in the original physical spatial variable. -/
def spatialHessian (D : Domain) (z ξ : ℂ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  fderiv ℝ (fderiv ℝ (regularLift D ξ)) z

/-- The actual one-centre/two-space derivative constructed by bounded evaluation. -/
def mixedSecond (D : Domain) {z ξ : ℂ} {r d : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region)
    (hd : 0<d) (hsep : Separated D d ξ) :
    ℂ →L[ℝ] (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :=
  (secondGradient D hr hball).comp (centerDerivative D hd hsep)

theorem mixedSecond_apply {D : Domain} {z ξ : ℂ} {r d : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region)
    (hd : 0<d) (hsep : Separated D d ξ) (h : ℂ) :
    mixedSecond D hr hball hd hsep h=fderiv ℝ (fderiv ℝ (linearLift D ξ h)) z :=
  secondGradient_eq_of_harmonic D hr hball
    (lift_spec D (linearData_continuous hd hsep h)).1
    (centerDerivative D hd hsep h) (centerDerivative_apply hd hsep h)

theorem norm_mixedSecond_le {D : Domain} {z ξ : ℂ} {r d : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region)
    (hd : 0<d) (hsep : Separated D d ξ) :
    ‖mixedSecond D hr hball hd hsep‖≤256/(r^2*d) := by
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  have H := mul_le_mul (norm_secondGradient_le D hr hball)
    (norm_centerDerivative_le hd hsep) (norm_nonneg (centerDerivative D hd hsep))
    (by positivity : 0≤64/r^2)
  convert H using 1; ring

/-- The displayed mixed map is the real centre derivative of the spatial Hessian. -/
theorem spatialHessian_hasFDerivAt {D : Domain} {z ξ : ℂ} {r d : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region)
    (hd : 0<d) (hsep : Separated D d ξ) :
    HasFDerivAt (spatialHessian D z) (mixedSecond D hr hball hd hsep) ξ := by
  have H := (secondGradient D hr hball).hasFDerivAt.comp ξ (regularFunction_hasFDerivAt hd hsep)
  apply H.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds ξ (by positivity : 0<d/8)] with η hη
  exact (secondGradient_regularFunction hr hball (half_pos hd)
    (separated_of_mem_ball hd hsep hη)).symm

theorem mixedSecond_derivative_eq {D : Domain} {z ξ : ℂ} {r d : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region)
    (hd : 0<d) (hsep : Separated D d ξ) (h k l : ℂ) :
    fderiv ℝ (fun η => fderiv ℝ (fderiv ℝ (regularLift D η)) z) ξ h k l=
      fderiv ℝ (fderiv ℝ (linearLift D ξ h)) z k l := by
  change fderiv ℝ (spatialHessian D z) ξ h k l=_
  rw [(spatialHessian_hasFDerivAt hr hball hd hsep).fderiv,mixedSecond_apply]

/-- Actual operator-norm C² centre dependence of the second spatial derivative. -/
theorem spatialHessian_contDiffOn_two {D : Domain} {z : ℂ} {r : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region) :
    ContDiffOn ℝ 2 (spatialHessian D z) D.region := by
  have H := (secondGradient D hr hball).contDiff.comp_contDiffOn
    (regularFunction_contDiffOn_two D)
  apply H.congr
  intro ξ hξ
  obtain ⟨d,hd,hsep⟩ := exists_separated_of_mem hξ
  exact (secondGradient_regularFunction hr hball hd hsep).symm

/-- The genuine spatial Hessian has the expected two-direction symmetry. -/
theorem spatialHessian_symmetric {D : Domain} {z ξ : ℂ} {d : ℝ}
    (hd : 0<d) (hsep : Separated D d ξ) (hz : z∈D.region) (h k : ℂ) :
    spatialHessian D z ξ h k=spatialHessian D z ξ k h :=
  ((regularLift_harmonic hd hsep).1 z hz).1.isSymmSndFDerivAt (by norm_num) h k

/-- Uniform physical control permits the actual spatial Hessian to be evaluated
at a moving spatial point and centre without assuming joint continuity. -/
theorem moving_spatialHessian_continuousAt {D : Domain} {ξ : ℂ}
    (hξ : ξ∈D.region) : ContinuousAt (fun η => spatialHessian D η η) ξ := by
  obtain ⟨d,hd,hsep⟩ := exists_separated_of_mem hξ
  obtain ⟨s,hs,hball⟩ := Metric.isOpen_iff.mp D.isOpen ξ hξ
  let r := s/2
  have hr : 0<r := half_pos hs
  have hclosed : closedBall ξ r⊆D.region :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hball
  have hc : ContinuousAt (regularFunction D) ξ :=
    (regularFunction_contDiffOn_two D).continuousOn.continuousAt (D.isOpen.mem_nhds hξ)
  have hb : Tendsto (fun η => (64/(r/2)^2)*‖regularFunction D η-regularFunction D ξ‖)
      (𝓝 ξ) (𝓝 0) := by
    simpa only [Pi.sub_apply,sub_self,norm_zero,mul_zero] using
      ((hc.sub (continuousAt_const (y := regularFunction D ξ))).norm.const_mul (64/(r/2)^2)).tendsto
  have hdiff : Tendsto (fun η => spatialHessian D η η-spatialHessian D η ξ)
      (𝓝 ξ) (𝓝 0) := by
    apply squeeze_zero_norm' _ hb
    filter_upwards [ball_mem_nhds ξ (by positivity : 0<min (d/8) (r/2))] with η hη
    have hdη : η∈ball ξ (d/8) := ball_subset_ball (min_le_left _ _) hη
    have hrη : ‖η-ξ‖≤r/2 :=
      (mem_ball_iff_norm.mp (ball_subset_ball (min_le_right _ _) hη)).le
    have hbη := moving_closedBall_subset hclosed hrη
    change ‖fderiv ℝ (fderiv ℝ (regularLift D η)) η-
      fderiv ℝ (fderiv ℝ (regularLift D ξ)) η‖≤_
    rw [←secondGradient_regularFunction (half_pos hr) hbη (half_pos hd)
      (separated_of_mem_ball hd hsep hdη),
      ←secondGradient_regularFunction (half_pos hr) hbη hd hsep,←map_sub]
    exact (secondGradient D (half_pos hr) hbη).le_of_opNorm_le
      (norm_secondGradient_le D (half_pos hr) hbη) _
  have hfixed : ContinuousAt (fun η => spatialHessian D η ξ) ξ :=
    ((regularLift_harmonic hd hsep).1 ξ hξ).1.fderiv_right (m := 1) (by norm_num)
      |>.continuousAt_fderiv (by norm_num)
  have H := hdiff.add hfixed
  change Tendsto (fun η => spatialHessian D η η) (𝓝 ξ) (𝓝 (spatialHessian D ξ ξ))
  simpa only [sub_add_cancel,zero_add] using H

theorem moving_spatialHessian_continuousOn (D : Domain) :
    ContinuousOn (fun ξ => spatialHessian D ξ ξ) D.region :=
  fun _ hξ => (moving_spatialHessian_continuousAt hξ).continuousWithinAt

end PDELibNextR25.HarmonicSecondRegularity
