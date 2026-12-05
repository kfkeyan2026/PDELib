import PDELibNextR24.Bubble.HarmonicSpatialDerivative

/-!
# Actual mixed centre / spatial derivatives of the Perron correction

Original private PDELib R24 proofs by OpenAI Codex /spatial_r24.
A spatial gradient of the actual Perron extension is a bounded evaluation map,
proved from the true Poisson oscillation in HarmonicSpatialDerivative. Applying
it to the accepted Banach-valued centre family gives actual mixed derivatives
and C² centre dependence of the physical spatial gradient, with explicit bound.
This is fixed spatial evaluation. Moving diagonal Robin regularity is separate.
Inherited PDELib/Mathlib authorship and personal research-use notices remain.
-/
noncomputable section
open Set Metric Real Filter Topology
namespace PDELibNextR24.HarmonicMixedRegularity
open PDELibNextR7.MovingProjection
open PDELibNextR8 HarmonicLift HarmonicCenter
open PDELibNextR9.HarmonicCenterC1
open PDELibNextR23.HarmonicCenterC2
open HarmonicSpatialDerivative

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

/-- The actual derivative in the spatial variable, keeping its original field. -/
def spatialGradient (D : Domain) (z ξ : ℂ) : ℂ →L[ℝ] ℝ :=
  fderiv ℝ (regularLift D ξ) z

/-- Constructed centre-to-spatial derivative, not a supplied mixed derivative. -/
def mixed (D : Domain) {z ξ : ℂ} {r d : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region)
    (hd : 0<d) (hsep : Separated D d ξ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (gradient D hr hball).comp (centerDerivative D hd hsep)

/-- The mixed map is exactly spatial differentiation of the actual centre lift. -/
theorem mixed_apply {D : Domain} {z ξ : ℂ} {r d : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region)
    (hd : 0<d) (hsep : Separated D d ξ) (h : ℂ) :
    mixed D hr hball hd hsep h=fderiv ℝ (linearLift D ξ h) z := by
  apply gradient_eq_of_harmonic D hr hball
    (lift_spec D (linearData_continuous hd hsep h)).1
    (centerDerivative D hd hsep h)
  exact centerDerivative_apply hd hsep h

theorem norm_mixed_le {D : Domain} {z ξ : ℂ} {r d : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region)
    (hd : 0<d) (hsep : Separated D d ξ) :
    ‖mixed D hr hball hd hsep‖≤16/(r*d) := by
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  have H := mul_le_mul (norm_gradient_le D hr hball)
    (norm_centerDerivative_le hd hsep) (norm_nonneg (centerDerivative D hd hsep))
    (by positivity : 0≤4/r)
  convert H using 1; ring

/-- The actual spatial gradient has the displayed genuine centre derivative. -/
theorem spatialGradient_hasFDerivAt {D : Domain} {z ξ : ℂ} {r d : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region)
    (hd : 0<d) (hsep : Separated D d ξ) :
    HasFDerivAt (spatialGradient D z) (mixed D hr hball hd hsep) ξ := by
  have H := (gradient D hr hball).hasFDerivAt.comp ξ (regularFunction_hasFDerivAt hd hsep)
  apply H.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds ξ (by positivity : 0<d/8)] with η hη
  exact (gradient_regularFunction hr hball (half_pos hd)
    (separated_of_mem_ball hd hsep hη)).symm

theorem fderiv_spatialGradient_eq {D : Domain} {z ξ : ℂ} {r d : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region)
    (hd : 0<d) (hsep : Separated D d ξ) :
    fderiv ℝ (spatialGradient D z) ξ=mixed D hr hball hd hsep :=
  (spatialGradient_hasFDerivAt hr hball hd hsep).fderiv

/-- Centre differentiation followed by spatial differentiation is an actual
mixed derivative of H, with explicit physical evaluation in both directions. -/
theorem mixed_derivative_eq {D : Domain} {z ξ : ℂ} {r d : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region)
    (hd : 0<d) (hsep : Separated D d ξ) (h k : ℂ) :
    fderiv ℝ (fun η => fderiv ℝ (regularLift D η) z) ξ h k=
      fderiv ℝ (linearLift D ξ h) z k := by
  change fderiv ℝ (spatialGradient D z) ξ h k=_
  rw [fderiv_spatialGradient_eq hr hball hd hsep,mixed_apply]

/-- The actual spatial gradient is C² in the centre in its operator norm. -/
theorem spatialGradient_contDiffOn_two {D : Domain} {z : ℂ} {r : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region) :
    ContDiffOn ℝ 2 (spatialGradient D z) D.region := by
  have H := (gradient D hr hball).contDiff.comp_contDiffOn
    (regularFunction_contDiffOn_two D)
  apply H.congr
  intro ξ hξ
  obtain ⟨d,hd,hsep⟩ := exists_separated_of_mem hξ
  exact (gradient_regularFunction hr hball hd hsep).symm

/-- Quantitative true spatial variation of the first centre derivative. -/
theorem linearLift_spatial_fderiv_bound {D : Domain} {z ξ : ℂ} {r d : ℝ}
    (hr : 0<r) (hball : closedBall z r⊆D.region)
    (hd : 0<d) (hsep : Separated D d ξ) (h : ℂ) :
    ‖fderiv ℝ (linearLift D ξ h) z‖≤(16/(r*d))*‖h‖ := by
  rw [←mixed_apply hr hball hd hsep]
  exact (mixed D hr hball hd hsep).le_of_opNorm_le (norm_mixed_le hr hball hd hsep) h

end PDELibNextR24.HarmonicMixedRegularity
