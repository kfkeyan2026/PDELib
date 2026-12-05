import PDELibNextR23.Bubble.HarmonicCenterSecondData
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Actual uniform second centre derivative of the Perron correction

Original private PDELib R23 proofs, 2026, by OpenAI Codex /robin_plan_r23.
The Hessian is the constructed Perron extension of the actual second boundary
variation. A quadratic remainder proves it is the derivative of the actual
Fréchet derivative of regularFunction, in the uniform closed-domain norm.
This is a centre/centre parameter block, not the Hessian of the Robin diagonal:
spatial and mixed derivatives are separate remaining work. Retain inherited
Mathlib/PDELib authorship and all personal research-use restrictions.
-/
noncomputable section
open Set Real Filter Topology
namespace PDELibNextR23.HarmonicCenterSecond
open PDELibNextR7.MovingProjection
open PDELibNextR8 HarmonicLift HarmonicCenter
open PDELibNextR9.HarmonicCenterC1
open HarmonicCenterSecondData

-- Fix the standard normed structures locally before elaborating iterated CLMs;
-- all four are the inherited instances, not alternate norms or topologies.
local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (ℂ →L[ℝ] C(closure D.region,ℝ)) :=
  inferInstance
local instance (D : Domain) : NormedSpace ℝ (ℂ →L[ℝ] C(closure D.region,ℝ)) := inferInstance

def secondBoundary (D : Domain) {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (k h : ℂ) : C(frontier D.region,ℝ) :=
  ⟨fun z => secondData ξ k h z,
    continuousOn_iff_continuous_domRestrict.mp (secondData_continuous hd hsep k h)⟩

def boundaryDirection (D : Domain) {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (k : ℂ) : ℂ →L[ℝ] C(frontier D.region,ℝ) :=
  LinearMap.mkContinuous
    { toFun := secondBoundary D hd hsep k
      map_add' := by
        intro h j
        ext z
        change secondData ξ k (h+j) z=secondData ξ k h z+secondData ξ k j z
        simp only [secondData,add_mul,add_div,Complex.add_re]
        ring
      map_smul' := by
        intro c h
        ext z
        change secondData ξ k (c • h) z=c*secondData ξ k h z
        rw [secondData,secondData,Complex.real_smul]
        rw [mul_assoc,mul_div_assoc,Complex.mul_re]
        simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        ring }
    ((4/d^2)*‖k‖) (fun h => by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro z
      exact secondData_bound hd (hsep z z.property))

def boundaryHessian (D : Domain) {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) :
    ℂ →L[ℝ] ℂ →L[ℝ] C(frontier D.region,ℝ) :=
  LinearMap.mkContinuous
    { toFun := boundaryDirection D hd hsep
      map_add' := by
        intro k j
        ext h z
        change secondData ξ (k+j) h z=secondData ξ k h z+secondData ξ j h z
        simp only [secondData,mul_add,add_div,Complex.add_re]
      map_smul' := by
        intro c k
        ext h z
        change secondData ξ (c • k) h z=c*secondData ξ k h z
        rw [secondData,secondData,Complex.real_smul]
        rw [show h*((c:ℂ)*k)=(c:ℂ)*(h*k) by ring,mul_div_assoc,Complex.mul_re]
        simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        ring }
    (4/d^2) (fun k => by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro h
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro z
      exact secondData_bound hd (hsep z z.property))

/-- The actual Perron lift of the second centre variation. -/
def hessian (D : Domain) {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) :
    ℂ →L[ℝ] ℂ →L[ℝ] C(closure D.region,ℝ) :=
  (ContinuousLinearMap.compL ℝ ℂ C(frontier D.region,ℝ) C(closure D.region,ℝ)
    (operator D)).comp (boundaryHessian D hd hsep)

theorem hessian_apply {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (k h : ℂ) :
    hessian D hd hsep k h=operator D (secondBoundary D hd hsep k h) := rfl

theorem hessian_trace {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (k h : ℂ) (z : frontier D.region) :
    hessian D hd hsep k h ⟨z,frontier_subset_closure z.property⟩=secondData ξ k h z :=
  extend_trace D (secondBoundary D hd hsep k h) z

theorem hessian_symmetric {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (k h : ℂ) :
    hessian D hd hsep k h=hessian D hd hsep h k := by
  rw [hessian_apply,hessian_apply]
  congr 1
  ext z
  exact secondData_symmetric ξ k h z

theorem norm_hessian_le {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) : ‖hessian D hd hsep‖≤4/d^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro k
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  rw [hessian_apply]
  apply (norm_extend_le D _).trans
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  exact secondData_bound hd (hsep z z.property)

/-- Uniform Taylor remainder for the actual first Fréchet derivative. -/
theorem fderiv_remainder {D : Domain} {d : ℝ} {ξ k : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) (hk : ‖k‖≤d/8) :
    ‖fderiv ℝ (regularFunction D) (ξ+k)-fderiv ℝ (regularFunction D) ξ-
      hessian D hd hsep k‖≤(8/d^3)*‖k‖^2 := by
  rw [(regularFunction_hasFDerivAt (by linarith : 0<d/2) (separated_shift hd hsep hk)).fderiv,
    (regularFunction_hasFDerivAt hd hsep).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  change ‖operator D (HarmonicCenter.boundaryDerivative D (by linarith : 0<d/2)
    (separated_shift hd hsep hk) h)-operator D (HarmonicCenter.boundaryDerivative D hd hsep h)-
    operator D (secondBoundary D hd hsep k h)‖≤_
  rw [←map_sub,←map_sub]
  apply (norm_extend_le D _).trans
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  exact linearData_second_remainder hd (hsep z z.property) (by linarith : ‖k‖≤d/2)

/-- The constructed Hessian is proved to differentiate the actual derivative,
not merely a selected formal expression. -/
theorem fderiv_hasFDerivAt {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) :
    HasFDerivAt (fderiv ℝ (regularFunction D)) (hessian D hd hsep) ξ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have hr : 0<min (d/8) (ε*d^3/8) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with k hk
  simp only [Metric.mem_ball,dist_zero_right] at hk
  have hsmall : ‖k‖≤d/8 := (lt_min_iff.mp hk).1.le
  have heps := (lt_min_iff.mp hk).2
  change ‖fderiv ℝ (regularFunction D) (ξ+k)-fderiv ℝ (regularFunction D) ξ-
    hessian D hd hsep k‖≤ε*‖k‖
  apply (fderiv_remainder hd hsep hsmall).trans
  have hK : (8/d^3)*‖k‖≤ε := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0<d^3)).mpr
    linarith
  calc
    (8/d^3)*‖k‖^2=((8/d^3)*‖k‖)*‖k‖ := by ring
    _≤ε*‖k‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)

theorem fderiv_fderiv_eq {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) :
    fderiv ℝ (fderiv ℝ (regularFunction D)) ξ=hessian D hd hsep :=
  (fderiv_hasFDerivAt hd hsep).fderiv

end PDELibNextR23.HarmonicCenterSecond
