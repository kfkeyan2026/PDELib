import PDELibNextR29.Bubble.SmoothBubbleParameters
import PDELibNextR27.Bubble.ResonantDisk
import PDELibNextR28.Bubble.EnergyJacobi

/-!
# Actual three-mode Jacobi equations on the whole physical plane

Original private PDELib R30 proofs by OpenAI Codex (contributor jacobi_defect_r30).
The translation equations are computed from the real Frechet derivatives of
actual rational functions; the scale equation reuses the independently accepted
R27 calculation with its correct sign. R29's genuine Laplacian scaling then
provides all positive scales and moving centres, including the centre itself.
These are classical whole-plane modes, not an assertion that they are the
Dirichlet kernel or that no other kernel elements exist. Preserve inherited
PDELib, Mathlib and DifferentialGeometry authorship/license notices.
Personal research use only; no external publication or transmission.
-/
noncomputable section
open Set InnerProductSpace
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR30.JacobiDefectModes
open PDELibNextR28.BubbleMomentModes (jacobi)
open PDELibNextR28.EnergyJacobi (coefficient)
open PDELibNextR29.SmoothBubbleBasis PDELibNextR29.SmoothBubbleParameters

set_option maxHeartbeats 2000000

/-- Every real linear combination of the two actual unit translation modes. -/
def translation (a b : ℝ) (z : ℂ) : ℝ := 2*(a*z.re+b*z.im)/(1+‖z‖^2)

def translationGradient (a b : ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (2*a/(1+‖z‖^2)-4*z.re*(a*z.re+b*z.im)/(1+‖z‖^2)^2) • Complex.reCLM +
  (2*b/(1+‖z‖^2)-4*z.im*(a*z.re+b*z.im)/(1+‖z‖^2)^2) • Complex.imCLM

private theorem sq_norm_cartesian (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply,pow_two]

theorem translation_fderiv (a b : ℝ) (z : ℂ) :
    HasFDerivAt (translation a b) (translationGradient a b z) z := by
  have hr := Complex.reCLM.hasFDerivAt (x:=z)
  have hi := Complex.imCLM.hasFDerivAt (x:=z)
  have hL := (hr.const_mul a).add (hi.const_mul b)
  have hQ := ((hr.pow 2).add (hi.pow 2)).const_add 1
  have hn : (1:ℝ)+(z.re^2+z.im^2)≠0 := by positivity
  have hInv := (hasDerivAt_inv hn).comp_hasFDerivAt z hQ
  have h := (hL.const_mul 2).mul hInv
  convert h using 1
  · funext w
    simp only [translation,sq_norm_cartesian,Complex.reCLM_apply,Complex.imCLM_apply,
      Pi.add_apply,Pi.mul_apply,Function.comp_apply,div_eq_mul_inv]
  · ext w
    simp [translationGradient,sq_norm_cartesian]
    field_simp
    ring

/-- Both genuine translation modes satisfy the actual classical Jacobi PDE. -/
theorem translation_equation (a b : ℝ) (z : ℂ) :
    -Laplacian.laplacian (translation a b) z =
      PDELibNextR27.ResonantDisk.potential z * translation a b z := by
  have hr := Complex.reCLM.hasFDerivAt (x:=z)
  have hi := Complex.imCLM.hasFDerivAt (x:=z)
  have hL := (hr.const_mul a).add (hi.const_mul b)
  have hQ := ((hr.pow 2).add (hi.pow 2)).const_add 1
  have hn : ((1:ℝ)+(z.re^2+z.im^2))≠0 := by positivity
  have hn2 : ((1:ℝ)+(z.re^2+z.im^2))^2≠0 := by positivity
  have hInv := (hasDerivAt_inv hn).comp_hasFDerivAt z hQ
  have hInv2 := (hasDerivAt_inv hn2).comp_hasFDerivAt z (hQ.pow 2)
  have hX := ((hInv.const_mul (2*a)).sub
    (((hr.const_mul 4).mul hL).mul hInv2)).smul_const Complex.reCLM
  have hY := ((hInv.const_mul (2*b)).sub
    (((hi.const_mul 4).mul hL).mul hInv2)).smul_const Complex.imCLM
  have H := hX.add hY
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Function.comp_apply,
    Complex.reCLM_apply,Complex.imCLM_apply,← sq_norm_cartesian,← div_eq_mul_inv] at H
  change HasFDerivAt (𝕜:=ℝ) (translationGradient a b) _ z at H
  have hf : fderiv ℝ (translation a b)=translationGradient a b :=
    funext fun w => (translation_fderiv a b w).fderiv
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,hf]
  rw [H.fderiv]
  simp [translation,PDELibNextR27.ResonantDisk.potential,sq_norm_cartesian]
  field_simp
  ring

/-- All three actual unit modes, with the inherited physical normalization. -/
theorem unit_equation (i : Fin 3) (z : ℂ) :
    -Laplacian.laplacian (jacobi 1 0 i) z=coefficient 1 0 z*jacobi 1 0 i z := by
  fin_cases i
  · change -Laplacian.laplacian (jacobi 1 0 0) z=coefficient 1 0 z*jacobi 1 0 0 z
    have he : jacobi 1 0 0 = -PDELibNextR27.ResonantDisk.mode := by
      funext w
      change (‖w-0‖^2-(1:ℝ)^2)/(1^2+‖w-0‖^2) = -((1-‖w‖^2)/(1+‖w‖^2))
      simp only [sub_zero,one_pow]
      ring
    rw [he,laplacian_neg]
    have H := PDELibNextR27.ResonantDisk.mode_equation z
    simpa [coefficient,PDELibNextR27.ResonantDisk.potential] using congrArg Neg.neg H
  · change -Laplacian.laplacian (jacobi 1 0 1) z=coefficient 1 0 z*jacobi 1 0 1 z
    have he : jacobi 1 0 1=translation 1 0 := by
      funext w
      rw [jacobi_rational (by norm_num)]
      simp [translation]
    rw [he]
    simpa [coefficient,PDELibNextR27.ResonantDisk.potential] using translation_equation 1 0 z
  · change -Laplacian.laplacian (jacobi 1 0 2) z=coefficient 1 0 z*jacobi 1 0 2 z
    have he : jacobi 1 0 2=translation 0 1 := by
      funext w
      rw [jacobi_rational (by norm_num)]
      simp [translation]
    rw [he]
    simpa [coefficient,PDELibNextR27.ResonantDisk.potential] using translation_equation 0 1 z

/-- The actual potential has the same exact inverse-square dilation as −Δ. -/
theorem coefficient_scaling {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) :
    coefficient δ ξ z=δ⁻¹^2*coefficient 1 0 (δ⁻¹ • (z-ξ)) := by
  simp only [coefficient,sub_zero,one_pow,mul_one]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),mul_pow]
  have hd : δ≠0 := hδ.ne'
  have hden : δ^2+‖z-ξ‖^2≠0 := by positivity
  have hden1 : 1+δ⁻¹^2*‖z-ξ‖^2≠0 := by positivity
  field_simp

/-- No kernel equation is supplied as data: all three genuine moving modes
solve the actual whole-plane Jacobi equation, also at their common centre. -/
theorem jacobi_equation {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) (z : ℂ) :
    -Laplacian.laplacian (jacobi δ ξ i) z=coefficient δ ξ z*jacobi δ ξ i z := by
  have he : jacobi δ ξ i=PDELibNextR29.SmoothBubbleScaling.rescale δ ξ (jacobi 1 0 i) :=
    funext fun w => jacobi_scaling hδ ξ w i
  rw [he,PDELibNextR29.SmoothBubbleScaling.source_rescale
    (jacobi_smooth (by norm_num : (0:ℝ)<1) 0 i 2),unit_equation,coefficient_scaling hδ]
  simp only [PDELibNextR29.SmoothBubbleScaling.rescale,mul_assoc]

end PDELibNextR30.JacobiDefectModes
