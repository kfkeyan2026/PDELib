import PDELibNextR29.Bubble.SmoothBubbleSource
import PDELibNextR29.Bubble.SmoothBubbleParameters
import PDELibNextR27.Bubble.ResonantDisk

/-!
# An explicit nonzero value of the actual dilation source

Original private PDELib R29 proof by OpenAI Codex /physical_sources_r29.
The actual smooth cut-off is locally one at the moving centre. We identify
its fixed-scale dilation profile with the negative of the accepted R27
resonant mode, reuse that mode's fully proved classical PDE, then apply the
actual R29 Laplacian scaling identity. This computes the genuine differentiated
source and checks both sign and inverse-square scale. Personal research use
only; retain all PDELib, DifferentialGeometry and Mathlib author notices.
-/
noncomputable section
open Set Metric MeasureTheory InnerProductSpace
open scoped Topology
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR29.SmoothBubbleSourceCenter
open SmoothBubbleBasis SmoothBubbleSource

/-- Every differentiated compact mode is genuinely Lebesgue integrable. -/
theorem source_integrable {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    Integrable (source hδ ξ i) :=
  (source_continuous hδ ξ i).integrable_of_hasCompactSupport (source_compact hδ ξ i)

/-- Compactly supported negative Laplacians have zero total source, proved
by actual integration by parts against the constant function. -/
theorem source_integral_zero {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    (∫ z : ℂ, source hδ ξ i z) = 0 := by
  have H := integral_smul_laplacian_eq_integral_laplacian_smul
    (μ:=volume) (basis_smooth hδ ξ i 2) (basis_compact hδ ξ i)
    (f:=fun _ : ℂ => (1:ℝ)) (fun _ _ => contDiffAt_const)
  simp only [laplacian_const,Pi.zero_apply,smul_eq_mul,mul_zero,
    integral_zero,mul_one] at H
  change (∫ z : ℂ, -Laplacian.laplacian (basis hδ ξ i) z) = 0
  rw [integral_neg,← H,neg_zero]

/-- The fixed smooth scale profile locally agrees with the negative resonant
mode; the sign is inherited from the actual R12 whole-bubble derivative. -/
theorem unit_basis_eventually :
    basis (by norm_num : (0:ℝ)<1) 0 0 =ᶠ[𝓝 (0:ℂ)]
      -PDELibNextR27.ResonantDisk.mode := by
  filter_upwards [(cutoff (by norm_num : (0:ℝ)<1) (0:ℂ)).eventuallyEq_one] with z hz
  rw [basis,hz]
  change 1*((‖z-0‖^2-(1:ℝ)^2)/(1^2+‖z-0‖^2)) =
    -((1-‖z‖^2)/(1+‖z‖^2))
  simp only [sub_zero,one_pow,one_mul]
  ring

/-- A concrete value of the actual negative Laplacian at the fixed centre. -/
theorem unit_source_center : source (by norm_num : (0:ℝ)<1) 0 0 0 = -8 := by
  unfold source
  rw [(laplacian_congr_nhds unit_basis_eventually).eq_of_nhds,laplacian_neg]
  have H := PDELibNextR27.ResonantDisk.mode_equation 0
  simp only [PDELibNextR27.ResonantDisk.potential_zero,
    PDELibNextR27.ResonantDisk.mode_zero,mul_one] at H
  change - -Laplacian.laplacian PDELibNextR27.ResonantDisk.mode 0 = -8
  linarith

/-- The physical scale source is nonzero at every moving centre, with its
actual sign and its actual inverse-square scale. -/
theorem scale_source_center {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    source hδ ξ 0 ξ = -8/δ^2 := by
  change -Laplacian.laplacian (basis hδ ξ 0) ξ = _
  rw [SmoothBubbleParameters.source_scaling hδ]
  simp only [sub_self,smul_zero]
  change δ⁻¹^2*source (by norm_num : (0:ℝ)<1) 0 0 0 = _
  rw [unit_source_center,inv_pow]
  ring

theorem scale_source_center_negative {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    source hδ ξ 0 ξ < 0 := by
  rw [scale_source_center hδ]
  exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hδ)

end PDELibNextR29.SmoothBubbleSourceCenter
