import PDELibNextR7.Bubble.ProjectionResidualBounds
import PDELibNextR7.Bubble.ProjectionExamples

/-!
# Real annulus residual estimates, uniform over moving centres
Original private PDELib implementation. These estimates verify the analytic
hypotheses in ProjectionResidualBounds using actual domain geometry. They do
not supply a missing linear inverse or claim that the residual is zero.
-/
noncomputable section
open Set Metric InnerProductSpace Real
namespace PDELibNextR7.MovingProjection

/-- Every selected centre has the SAME closed interior comparison disk. -/
theorem annulus_interior_ball {ξ : ℂ} (hξ : ‖ξ‖=3/4) :
    closedBall ξ (1/8) ⊆ annulus.region := by
  intro z hz
  have hd := mem_closedBall_iff_norm.mp hz
  have hn := abs_le.mp (abs_norm_sub_norm_le z ξ)
  change 1/2<‖z‖ ∧ ‖z‖<1
  rw [hξ] at hn
  constructor <;> linarith [hn.1,hn.2]

theorem annulus_outer_distance {ξ : ℂ} (hξ : ‖ξ‖=3/4) :
    ∀ z ∈ frontier annulus.region, ‖z-ξ‖≤2 := by
  intro z hz
  have hzcl : z ∈ closure annulus.region := frontier_subset_closure hz
  change z ∈ closure (PDELib.Elliptic.AnnulusDirichlet.domain (1/2)) at hzcl
  rw [PDELib.Elliptic.AnnulusDirichlet.closure_domain (by norm_num) (by norm_num)] at hzcl
  have H := norm_sub_le z ξ
  rw [hξ] at H
  linarith [hzcl.2]

/-- A fully explicit near-centre factor for all centres on |ξ|=3/4. -/
def annulusFactor (a : ℝ) (ξ z : ℂ) :=
  32*regularAmplitude (1/4) 2*‖z-ξ‖+32*a

theorem annulus_factor_eq (a : ℝ) (ξ z : ℂ) :
    residualFactor (1/4) 2 (1/8) a ξ z=annulusFactor a ξ z := by
  unfold residualFactor annulusFactor
  ring

theorem annulus_residual_near_center {a : ℝ} (ha : 0<a) {ξ z : ℂ}
    (hξ : ‖ξ‖=3/4) (hz : ‖z-ξ‖≤1/16) :
    |-Laplacian.laplacian (projected annulus a ξ) z-
      matchingLoad annulus a ξ*Real.exp (projected annulus a ξ z)|≤
      (8*a/(a+sqDist ξ z)^2)*Real.exp (annulusFactor a ξ z)*annulusFactor a ξ z := by
  simpa only [annulus_factor_eq] using projected_residual_near_center ha
    (by norm_num : (0:ℝ)<1/4) (by norm_num : (0:ℝ)<1/8)
    (annulus_center_separated hξ) (annulus_outer_distance hξ) (annulus_interior_ball hξ)
    (show ‖z-ξ‖≤(1/8:ℝ)/2 by norm_num; exact hz)

def annulusCoreConstant := 32*regularAmplitude (1/4) 2+32

theorem annulusCoreConstant_positive : 0<annulusCoreConstant := by
  unfold annulusCoreConstant
  have H := regularAmplitude_nonneg (1/4) 2
  linarith

/-- On the actual shrinking bubble core |z−ξ|≤√a, the exponent defect tends to
zero with the explicit uniform bound C√a. -/
theorem annulus_factor_on_core {a : ℝ} (ha : 0<a) (ha1 : a≤1) {ξ z : ℂ}
    (hz : ‖z-ξ‖≤Real.sqrt a) :
    annulusFactor a ξ z≤annulusCoreConstant*Real.sqrt a := by
  have hsa := Real.sq_sqrt ha.le
  have hsp := Real.sqrt_nonneg a
  have hs1 : Real.sqrt a≤1 := (Real.sqrt_le_one).mpr ha1
  have has : a≤Real.sqrt a := by nlinarith
  have hM := regularAmplitude_nonneg (1/4) 2
  unfold annulusFactor annulusCoreConstant
  nlinarith [mul_le_mul_of_nonneg_left hz (show 0≤32*regularAmplitude (1/4) 2 by positivity)]

/-- Genuine uniform relative residual smallness on the shrinking physical
core, for 0<a≤1/256. The displayed coefficient is the actual bubble density. -/
theorem annulus_residual_on_core {a : ℝ} (ha : 0<a) (haSmall : a≤1/256) {ξ z : ℂ}
    (hξ : ‖ξ‖=3/4) (hz : ‖z-ξ‖≤Real.sqrt a) :
    |-Laplacian.laplacian (projected annulus a ξ) z-
      matchingLoad annulus a ξ*Real.exp (projected annulus a ξ z)|≤
      (8*a/(a+sqDist ξ z)^2)*Real.exp (annulusCoreConstant*Real.sqrt a)*
        (annulusCoreConstant*Real.sqrt a) := by
  have hs : Real.sqrt a≤1/16 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by nlinarith⟩
  have H := annulus_residual_near_center ha hξ (hz.trans hs)
  have hB := annulus_factor_on_core ha (by linarith) hz
  have hB0 : 0≤annulusFactor a ξ z := by
    unfold annulusFactor
    have H := regularAmplitude_nonneg (1/4) 2
    positivity
  exact H.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB) (by positivity)) hB hB0 (by positivity))


/-- The proved uniform core bound actually tends to zero as the scale vanishes. -/
theorem annulus_relative_bound_tendsto_zero :
    Filter.Tendsto (fun a : ℝ => Real.exp (annulusCoreConstant*Real.sqrt a)*
      (annulusCoreConstant*Real.sqrt a)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hc : Continuous (fun a : ℝ => Real.exp (annulusCoreConstant*Real.sqrt a)*
      (annulusCoreConstant*Real.sqrt a)) := by fun_prop
  simpa using hc.continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) (x:=(0:ℝ))

end PDELibNextR7.MovingProjection

