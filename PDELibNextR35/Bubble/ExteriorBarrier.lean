import PDELibNextR30.Bubble.JacobiDefectModes
import PDELib.External.DifferentialGeometry.Analysis.InnerProductSpace.Laplacian

/-!
# An explicit strict exterior barrier for the planar Jacobi operator

Original private PDELib R35 proofs by OpenAI Codex (contributor barrier_r35).
The reciprocal radius and its actual Cartesian second derivative are computed,
then the positive function 2-R/|z| dominates the actual unit Liouville potential
outside radius R. No comparison principle or inverse estimate is assumed.
Retain Mathlib, DifferentialGeometry and all inherited PDELib author notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR35.ExteriorBarrier
open PDELibNextR28.EnergyJacobi (coefficient coefficient_nonneg)

set_option maxHeartbeats 2000000

/-- The exterior supersolution, with values between one and two. -/
def barrier (R : ℝ) (z : ℂ) : ℝ := 2-R/‖z‖

private theorem sq_norm_cartesian (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply,pow_two]

private theorem norm_fderiv {z : ℂ} (hz : z≠0) :
    HasFDerivAt (fun w : ℂ => ‖w‖)
      ((z.re/‖z‖) • Complex.reCLM + (z.im/‖z‖) • Complex.imCLM) z := by
  have hn : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
  have hq := ((Complex.reCLM.hasFDerivAt (x:=z)).pow 2).add
    ((Complex.imCLM.hasFDerivAt (x:=z)).pow 2)
  have hq0 : z.re^2+z.im^2≠0 := by rw [← sq_norm_cartesian]; exact pow_ne_zero 2 hn
  have hs := hq.sqrt hq0
  convert hs using 1
  · funext w
    change ‖w‖ = Real.sqrt (w.re^2+w.im^2)
    rw [← sq_norm_cartesian,Real.sqrt_sq (norm_nonneg _)]
  · ext w
    simp [← sq_norm_cartesian,Real.sqrt_sq (norm_nonneg _)]
    field_simp

/-- Actual gradient of the reciprocal radius, away from its pole. -/
def inverseGradient (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (-z.re/‖z‖^3) • Complex.reCLM + (-z.im/‖z‖^3) • Complex.imCLM

theorem inverse_fderiv {z : ℂ} (hz : z≠0) :
    HasFDerivAt (fun w : ℂ => ‖w‖⁻¹) (inverseGradient z) z := by
  have hn : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
  have h := (hasDerivAt_inv hn).comp_hasFDerivAt z (norm_fderiv hz)
  convert! h using 1
  ext w
  simp [inverseGradient]
  field_simp

/-- The exact physical Laplacian of reciprocal radius in dimension two. -/
theorem inverse_laplacian {z : ℂ} (hz : z≠0) :
    Laplacian.laplacian (fun w : ℂ => ‖w‖⁻¹) z = ‖z‖⁻¹^3 := by
  have hn : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
  have hN := norm_fderiv hz
  have hI := (hasDerivAt_inv (pow_ne_zero 3 hn)).comp_hasFDerivAt z (hN.pow 3)
  have hX := ((Complex.reCLM.hasFDerivAt (x:=z)).neg.mul hI).smul_const Complex.reCLM
  have hY := ((Complex.imCLM.hasFDerivAt (x:=z)).neg.mul hI).smul_const Complex.imCLM
  have H := hX.add hY
  have hgrad : (fderiv ℝ (fun w : ℂ => ‖w‖⁻¹)) =ᶠ[𝓝 z] inverseGradient := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact (inverse_fderiv hw).fderiv
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [hgrad.fderiv_eq]
  change HasFDerivAt (𝕜:=ℝ) (fun w => (-w.re*(‖w‖^3)⁻¹) • Complex.reCLM +
      (-w.im*(‖w‖^3)⁻¹) • Complex.imCLM) _ z at H
  have he : (fun w : ℂ => (-w.re*(‖w‖^3)⁻¹) • Complex.reCLM +
      (-w.im*(‖w‖^3)⁻¹) • Complex.imCLM)=inverseGradient := by
    funext w; simp only [inverseGradient,div_eq_mul_inv]
  rw [he] at H
  rw [H.fderiv]
  simp
  field_simp
  nlinarith [sq_norm_cartesian z]

/-- Smoothness is required only away from the physical pole. -/
theorem barrier_smooth {z : ℂ} (hz : z≠0) (R : ℝ) (n : ℕ∞ω) :
    ContDiffAt ℝ n (barrier R) z := by
  exact contDiffAt_const.sub (contDiffAt_const.div
    (contDiffAt_norm ℝ hz) (norm_ne_zero_iff.mpr hz))

/-- The strict sign comes from the computed Laplacian, not supplied PDE data. -/
theorem barrier_laplacian {z : ℂ} (hz : z≠0) (R : ℝ) :
    Laplacian.laplacian (barrier R) z = -R/‖z‖^3 := by
  have hI : ContDiffAt ℝ 2 (fun w : ℂ => ‖w‖⁻¹) z :=
    (contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)
  change Laplacian.laplacian (fun w : ℂ => 2-R*‖w‖⁻¹) z = _
  calc
    _ = Laplacian.laplacian (fun _ : ℂ => (2:ℝ)) z -
        Laplacian.laplacian (R • (fun w : ℂ => ‖w‖⁻¹)) z := by
      simpa only [Pi.sub_def,Pi.smul_def,smul_eq_mul] using
        (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℂ => (2:ℝ)) z).laplacian_sub
          (hI.const_smul R)
    _ = _ := by
      rw [laplacian_const,laplacian_smul R hI,inverse_laplacian hz]
      simp only [smul_eq_mul,Pi.zero_apply,zero_sub,inv_pow,div_eq_mul_inv,neg_mul]

/-- Positive and uniformly bounded on the actual exterior region. -/
theorem barrier_bounds {R : ℝ} (hR : 0<R) {z : ℂ} (hz : R≤‖z‖) :
    1≤barrier R z ∧ barrier R z≤2 := by
  have hn : 0<‖z‖ := hR.trans_le hz
  have hq0 : 0≤R/‖z‖ := div_nonneg hR.le hn.le
  have hq1 : R/‖z‖≤1 := (div_le_one hn).mpr hz
  constructor <;> unfold barrier <;> linarith

/-- The rational unit potential is bounded by its actual quartic tail. -/
theorem coefficient_tail {z : ℂ} (hz : z≠0) : coefficient 1 0 z≤8/‖z‖^4 := by
  have hn : 0<‖z‖ := norm_pos_iff.mpr hz
  simp only [coefficient,one_pow,mul_one,sub_zero]
  apply div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤8) (by positivity)
  nlinarith [sq_nonneg ‖z‖]

/-- A strict positive supersolution with a scale-free cubic forcing weight. -/
theorem strict_supersolution {R : ℝ} (hR : 8≤R) {z : ℂ} (hz : R≤‖z‖) :
    (R/2)/‖z‖^3 ≤ -(Laplacian.laplacian (barrier R) z +
      coefficient 1 0 z*barrier R z) := by
  have hR0 : 0<R := by linarith
  have hn : 0<‖z‖ := hR0.trans_le hz
  have hz0 : z≠0 := norm_pos_iff.mp hn
  have hw := (barrier_bounds hR0 hz).2
  have hc := coefficient_tail hz0
  have hprod : (64:ℝ)≤R*‖z‖ := by
    nlinarith [mul_nonneg (show 0≤R-8 by linarith) (show 0≤‖z‖-8 by linarith)]
  have htail : 16/‖z‖^4 ≤ (R/2)/‖z‖^3 := by
    have hnum : (16:ℝ)≤R*‖z‖/2 := by linarith
    have H := div_le_div_of_nonneg_right hnum (pow_nonneg hn.le 4)
    convert H using 1
    field_simp
  have hvw : coefficient 1 0 z*barrier R z ≤ (R/2)/‖z‖^3 := by
    calc
      _ ≤ coefficient 1 0 z*2 := mul_le_mul_of_nonneg_left hw (coefficient_nonneg 1 0 z)
      _ ≤ (8/‖z‖^4)*2 := mul_le_mul_of_nonneg_right hc (by norm_num)
      _ = 16/‖z‖^4 := by ring
      _ ≤ _ := htail
  rw [barrier_laplacian hz0]
  have hid : -R / ‖z‖ ^ 3 = -(2 * ((R / 2) / ‖z‖ ^ 3)) := by ring
  rw [hid]
  linarith

end PDELibNextR35.ExteriorBarrier
