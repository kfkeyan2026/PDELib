module

public import PDELib.Elliptic.DiskGreen
public import PDELib.External.DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.Distribution
public import PDELib.External.DifferentialGeometry.Analysis.Integration.Integral.Laplacian

/-! # Point sources for the Dirichlet Green kernel of the disk

The normalization is for the planar Lebesgue measure and the positive operator
`-Δ`. Test functions have compact support contained in the open disk. 
对任意盘内极点，证明该圆盘 Green 函数的负 Laplace 分布为相应点质量。
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set InnerProductSpace
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELib.Elliptic.DiskGreen

private theorem log_test (w : ℂ) {f : ℂ → ℝ} (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f) :
    Integrable (fun z => Real.log ‖z-w‖ * Laplacian.laplacian f z) ∧
      ∫ z, Real.log ‖z-w‖ * Laplacian.laplacian f z = 2 * Real.pi * f w := by
  let e := fun z : ℂ => Real.log ‖z-w‖ * Laplacian.laplacian f z
  let φ := fun z : ℂ => f (w-z)
  have hd : ContDiff ℝ 2 φ := hf.comp (contDiff_const.sub contDiff_id)
  have hcomp : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft w)
  have hrewrite (z : ℂ) : e (w-z) = Real.log ‖z‖ * Laplacian.laplacian φ z := by
    simp only [e, φ, laplacian_comp_const_sub, show w-z-w = -z by abel, norm_neg]
  constructor
  · change Integrable e
    apply ((volume.measurePreserving_sub_left w).integrable_comp_emb
      (Homeomorph.subLeft w).toMeasurableEquiv.measurableEmbedding (g := e)).mp
    simpa only [Function.comp_def, hrewrite] using integrable_log_norm_mul_laplacian hcomp hd
  · change ∫ z, e z = _
    rw [← integral_sub_left_eq_self e volume w]
    simp_rw [hrewrite]
    simpa [φ] using integral_log_norm_mul_laplacian hcomp hd

/-- The unit disk Green kernel represents evaluation at its pole against the
negative Laplacian of every compactly supported twice differentiable test. -/
theorem integral_kernel_neg_laplacian {w : ℂ} (hw : ‖w‖ < 1) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 1) :
    ∫ z, kernel w z * (-Laplacian.laplacian φ z) = φ w := by
  let D := Laplacian.laplacian φ
  have hhd (x : ℂ) (hx : x ∈ tsupport φ) := harmonic_regularPart hw (mem_ball_zero_iff.mp (hs hx)).le
  have hparts := integral_smul_laplacian_eq_integral_laplacian_smul (μ := volume) hφ hc
    (fun x hx => (hhd x hx).1)
  have himg : ∫ z, regularPart w z * D z = 0 := by
    have hzero (z : ℂ) : φ z * Laplacian.laplacian (regularPart w) z = 0 := by
      by_cases hz : z ∈ tsupport φ
      · simp [(hhd z hz).2.self_of_nhds]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    calc
      _ = ∫ z, Laplacian.laplacian φ z • regularPart w z := by
        apply integral_congr_ae
        filter_upwards with z
        exact mul_comm _ _
      _ = ∫ z, φ z • Laplacian.laplacian (regularPart w) z := hparts.symm
      _ = 0 := by simp only [smul_eq_mul, hzero, integral_zero]
  have hi : Integrable (fun z => regularPart w z * D z) := by
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
    · have hcont : ContinuousOn (regularPart w) (tsupport φ) :=
        fun x hx => (hhd x hx).1.continuousAt.continuousWithinAt
      exact (hcont.mul (continuous_laplacian_complex hφ).continuousOn).integrableOn_compact hc
    · intro x hx
      apply tsupport_laplacian_subset φ
      apply subset_tsupport
      intro hz
      exact hx (show regularPart w x * D x = 0 by change _ * Laplacian.laplacian φ x = 0; rw [hz, mul_zero])
  obtain ⟨hiLog, hLog⟩ := log_test w hc hφ
  have hmul (z : ℂ) : kernel w z * (-Laplacian.laplacian φ z) =
      (Real.log ‖z-w‖ * D z - regularPart w z * D z) / (2 * Real.pi) := by
    simp only [kernel, D, div_eq_mul_inv]
    ring
  simp_rw [hmul]
  rw [integral_div, integral_sub hiLog hi, himg, sub_zero, hLog]
  field_simp

end PDELib.Elliptic.DiskGreen
