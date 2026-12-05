import PDELibNextR7.Bubble.ProjectionResidual
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Genuine local residual smallness for the constructed moving projection
Original private PDELib proofs. Interior oscillation is DERIVED from the Poisson
kernel estimates, not assumed as a gradient bound. The physical projected
Gelfand residual consequently has a near-centre O(|z-ξ|+a) factor with explicit
geometric constants. This remains separate from a global weighted inverse.
-/
noncomputable section
open Set Metric InnerProductSpace Real Complex
namespace PDELibNextR7.MovingProjection

/-- Quantitative first-order oscillation of the physical Poisson kernel. -/
theorem poissonKernel_near_center {c z w : ℂ} {r : ℝ}
    (hr : 0<r) (hz : z ∈ sphere c r) (hw : ‖w-c‖≤r/2) :
    |poissonKernel c w z-1| ≤ 4*‖w-c‖/r := by
  have hwball : w ∈ ball c r := mem_ball_iff_norm.mpr (by linarith)
  have hhigh := re_herglotzRieszKernel_le hz hwball
  have hlow := le_re_herglotzRieszKernel hz hwball
  have hm : 0<r-‖w-c‖ := by linarith
  have hp : 0<r+‖w-c‖ := by positivity
  have H : (r+‖w-c‖)/(r-‖w-c‖)-1 ≤ 4*‖w-c‖/r := by
    rw [sub_le_iff_le_add,div_le_iff₀ hm]
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [show r*((4*‖w-c‖/r+1)*(r-‖w-c‖))=(4*‖w-c‖+r)*(r-‖w-c‖) by field_simp]
    nlinarith [mul_nonneg (norm_nonneg (w-c)) (show 0≤r-2*‖w-c‖ by linarith)]
  have L : -(4*‖w-c‖/r) ≤ (r-‖w-c‖)/(r+‖w-c‖)-1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ hp]
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [show r*((- (4*‖w-c‖/r)+1)*(r+‖w-c‖))=(-4*‖w-c‖+r)*(r+‖w-c‖) by field_simp]
    nlinarith [norm_nonneg (w-c),mul_nonneg hr.le (norm_nonneg (w-c)),sq_nonneg ‖w-c‖]
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  change |((z-c+(w-c))/((z-c)-(w-c))).re-1| ≤ _
  exact abs_le.mpr ⟨L.trans (by linarith), (by linarith)⟩


/-- A local harmonic oscillation estimate, proved from the actual Poisson
representation. No gradient or Lipschitz estimate is an input. -/
theorem harmonic_near_center {f : ℂ → ℝ} {c w : ℂ} {r M : ℝ}
    (hr : 0<r) (hf : HarmonicContOnCl f (ball c r))
    (hb : ∀ z ∈ sphere c r, |f z|≤M) (hw : ‖w-c‖≤r/2) :
    |f w-f c|≤(4*M/r)*‖w-c‖ := by
  have hwball : w ∈ ball c r := mem_ball_iff_norm.mpr (by linarith)
  have hc : ContinuousOn f (sphere c r) := hf.continuousOn_ball.mono sphere_subset_closedBall
  have hk : ContinuousOn (poissonKernel c w) (sphere c r) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    apply Complex.continuous_re.comp_continuousOn
    have H := continuousOn_herglotzRieszKernel_sphere (c:=c) (w:=w) (R:=r)
      (show w ∉ sphere c |r| by
        rw [abs_of_pos hr]
        exact fun hs => (mem_sphere.mp hs).not_lt (mem_ball.mp hwball))
    simpa only [abs_of_pos hr] using H
  have hi : CircleIntegrable f c r := hc.circleIntegrable hr.le
  have hki : CircleIntegrable (poissonKernel c w • f) c r := (hk.smul hc).circleIntegrable hr.le
  have hc0 : circleAverage f c r=f c := by
    have H : HarmonicContOnCl f (ball c |r|) := by simpa only [abs_of_pos hr] using hf
    exact H.circleAverage_eq
  have he : f w-f c=circleAverage (fun z => (poissonKernel c w z-1)*f z) c r := by
    rw [← hf.circleAverage_poissonKernel_smul hwball,← hc0,← circleAverage_sub hki hi]
    apply congrArg (fun g : ℂ → ℝ => circleAverage g c r)
    funext z
    simp only [Pi.sub_apply,smul_eq_mul,Pi.mul_apply]
    ring
  rw [he]
  apply abs_circleAverage_le_circleAverage_abs.trans
  apply circleAverage_mono_on_of_le_circle
    (((hk.sub continuousOn_const).mul hc).abs.circleIntegrable hr.le)
  intro z hz
  rw [abs_of_pos hr] at hz
  change |(poissonKernel c w z-1)*f z|≤_
  rw [abs_mul]
  calc
    _ ≤ (4*‖w-c‖/r)*M := mul_le_mul (poissonKernel_near_center hr hz hw) (hb z hz)
      (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- A purely geometric amplitude bound for the actual regular harmonic lift. -/
def regularAmplitude (d R : ℝ) := 4*(|Real.log d|+|Real.log R|)

theorem regularAmplitude_nonneg (d R : ℝ) : 0≤regularAmplitude d R := by
  unfold regularAmplitude; positivity

theorem regularData_bound {d R : ℝ} {ξ z : ℂ} (hd : 0<d)
    (hlo : d≤‖z-ξ‖) (hhi : ‖z-ξ‖≤R) :
    |regularData ξ z|≤regularAmplitude d R := by
  have hn : 0<‖z-ξ‖ := hd.trans_le hlo
  have hR : 0<R := hn.trans_le hhi
  have h1 := Real.log_le_log hd hlo
  have h2 := Real.log_le_log hn hhi
  have hb : |Real.log ‖z-ξ‖| ≤ |Real.log d|+|Real.log R| := by
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (Real.log d),abs_nonneg (Real.log R)]
    · linarith [le_abs_self (Real.log R),abs_nonneg (Real.log d)]
  unfold regularData sqDist regularAmplitude
  rw [Real.log_pow,abs_mul]
  norm_num
  nlinarith

theorem regularLift_bound {D : Domain} {d R : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ)
    (houter : ∀ z ∈ frontier D.region, ‖z-ξ‖≤R) :
    ∀ z ∈ closure D.region, |regularLift D ξ z|≤regularAmplitude d R := by
  have H := lift_bounds D (regularData_continuous hd hsep)
    (fun z hz => abs_le.mp (regularData_bound hd (hsep z hz) (houter z hz)))
  exact fun z hz => abs_le.mpr (H z hz)

/-- Derived linear spatial oscillation near the centre, uniform in scale a. -/
theorem regularLift_near_center {D : Domain} {d R r : ℝ} {ξ z : ℂ}
    (hd : 0<d) (hr : 0<r) (hsep : Separated D d ξ)
    (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hball : closedBall ξ r ⊆ D.region) (hz : ‖z-ξ‖≤r/2) :
    |regularLift D ξ z-regularLift D ξ ξ|≤(4*regularAmplitude d R/r)*‖z-ξ‖ := by
  have hH := regularLift_harmonic hd hsep
  apply harmonic_near_center hr
    (hH.mono (ball_subset_closedBall.trans hball)) _ hz
  exact fun w hw => regularLift_bound hd hsep houter w
    (subset_closure (hball (sphere_subset_closedBall hw)))


/-- The explicit small near-centre factor, before any norm conversion. -/
def residualFactor (d R r a : ℝ) (ξ z : ℂ) :=
  (4*regularAmplitude d R/r)*‖z-ξ‖+2*a/d^2

theorem residualFactor_nonneg {d r a : ℝ} (hd : 0<d) (hr : 0<r) (ha : 0≤a)
    (R : ℝ) (ξ z : ℂ) : 0≤residualFactor d R r a ξ z := by
  unfold residualFactor
  have hM := regularAmplitude_nonneg d R
  positivity

theorem exponential_difference_bound {v B : ℝ} (hv : |v|≤B) :
    |Real.exp v-1|≤Real.exp B*B := by
  have hB : 0≤B := (abs_nonneg v).trans hv
  have H := (convex_Icc (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=Real.exp) (f':=Real.exp) (s:=Icc (-B) B)
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx => by simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos x)] using Real.exp_le_exp.mpr hx.2)
    (x:=(0:ℝ)) (y:=v) (by constructor <;> linarith) (abs_le.mp hv)
  have H' : |Real.exp v-1|≤Real.exp B*|v| := by simpa only [Real.norm_eq_abs,Real.exp_zero,sub_zero] using H
  exact H'.trans (mul_le_mul_of_nonneg_left hv (Real.exp_pos B).le)

/-- The exponent defect is proved small from geometry and the actual Perron
solution, without assuming bounds on a derivative of its harmonic lift. -/
theorem exponent_defect_bound {D : Domain} {a d R r : ℝ} {ξ z : ℂ}
    (ha : 0≤a) (hd : 0<d) (hr : 0<r) (hsep : Separated D d ξ)
    (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hball : closedBall ξ r ⊆ D.region) (hz : ‖z-ξ‖≤r/2) :
    |regularLift D ξ z-regularLift D ξ ξ+error D a ξ z|≤residualFactor d R r a ξ z := by
  have hzD : z ∈ D.region := hball (mem_closedBall_iff_norm.mpr (by linarith))
  have hH := regularLift_near_center hd hr hsep houter hball hz
  have hE := (error_harmonic_bounds ha hd hsep).2 z (subset_closure hzD)
  have H := abs_add_le (regularLift D ξ z-regularLift D ξ ξ) (error D a ξ z)
  rw [abs_of_nonneg hE.1] at H
  unfold residualFactor
  linarith

/-- Genuine near-centre residual bound in the original PDE. Every analytic
estimate on its right-hand side has been derived from the domain geometry. -/
theorem projected_residual_near_center {D : Domain} {a d R r : ℝ} {ξ z : ℂ}
    (ha : 0<a) (hd : 0<d) (hr : 0<r) (hsep : Separated D d ξ)
    (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hball : closedBall ξ r ⊆ D.region) (hz : ‖z-ξ‖≤r/2) :
    |-Laplacian.laplacian (projected D a ξ) z-
      matchingLoad D a ξ*Real.exp (projected D a ξ z)|≤
      (8*a/(a+sqDist ξ z)^2)*Real.exp (residualFactor d R r a ξ z)*
        residualFactor d R r a ξ z := by
  have hzD : z ∈ D.region := hball (mem_closedBall_iff_norm.mpr (by linarith))
  rw [projected_gelfand_residual ha hd hsep hzD,abs_mul,
    abs_of_nonneg (show 0≤8*a/(a+sqDist ξ z)^2 by positivity),abs_sub_comm]
  have H := exponential_difference_bound (exponent_defect_bound ha.le hd hr hsep houter hball hz)
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring)

end PDELibNextR7.MovingProjection


