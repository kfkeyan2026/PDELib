import PDELibNextR28.Bubble.BubbleMomentModes
import PDELibNextR20.Bubble.AugmentedSourceFourierTrig
import PDELibNextR13.Bubble.PolarSupport
import PDELibNextR14.Bubble.PhysicalWeakGeometry

/-!
# Actual Fourier coefficients of the three entire-plane Jacobi modes

Original private PDELib R33 proofs by OpenAI Codex (contributor jacobi_fourier_r33),
2026. The physical rational modes are inherited without changing their scale,
translation, or angular normalization. The R20 trigonometric integrals compute
their actual R19 Fourier coefficients. No modal identity is assumed. Mathlib
and inherited PDELib authors and source notices are retained. Private research
use only; this file is not a complete general-domain complement inverse.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR33.JacobiFourier
open PDELibNextR28.BubbleMomentModes (jacobi)
open PDELibNextR19.ClassicalFourier (coefficient)
open PDELibNextR19.ClassicalFourierCalculus (average trig)
open PDELibNextR13.PolarDifferential (point pullback)
open PDELibNextR13.PolarSupport
open PDELibNextR14.PhysicalWeakGeometry (point_re point_im)
open PDELibNextR20.AugmentedSourceFourierTrig
open PDELibNextR7.TranslationGreen (w)
open PDELibBubble.Jacobi (z)

/-- The actual physical scale mode pulls back to the bounded logarithmic mode. -/
theorem pullback_scale {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (t θ : ℝ) :
    jacobi δ ξ 0 (point δ ξ t θ)=z t := by
  have hn : point δ ξ t θ-ξ≠0 := by
    apply norm_ne_zero_iff.mp
    rw [point_distance hδ]
    exact (mul_pos hδ (Real.exp_pos t)).ne'
  change PDELibNextR12.PhysicalScale.mode δ (point δ ξ t θ-ξ)=z t
  rw [PDELibNextR12.PhysicalScale.mode_log hδ hn,point_distance hδ]
  simp only [PDELibNextR10.PhysicalOrthogonality.logRadius,
    mul_div_cancel_left₀ _ hδ.ne',Real.log_exp]

/-- Each physical translation pulls back to its actual first angular harmonic. -/
theorem pullback_translation (c : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (t θ : ℝ) :
    jacobi δ ξ (if c then 1 else 2) (point δ ξ t θ)=w t*trig c 1 θ := by
  have hr : δ*Real.exp t≠0 := mul_ne_zero hδ.ne' (Real.exp_ne_zero _)
  have hl : PDELibNextR10.PhysicalOrthogonality.logRadius δ (δ*Real.exp t)=t := by
    simp only [PDELibNextR10.PhysicalOrthogonality.logRadius,
      mul_div_cancel_left₀ _ hδ.ne',Real.log_exp]
  cases c
  · simp only [trig,Bool.false_eq_true,ite_false,Nat.cast_one,one_mul]
    change PDELibNextR11.PhysicalTranslations.dipole δ w Complex.I
      (point δ ξ t θ-ξ)=w t*Real.sin θ
    simp only [PDELibNextR11.PhysicalTranslations.dipole,
      point_distance hδ ξ t θ,point_re,point_im,hl,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,zero_add]
    field_simp
  · simp only [trig,ite_true,Nat.cast_one,one_mul]
    change PDELibNextR11.PhysicalTranslations.dipole δ w 1
      (point δ ξ t θ-ξ)=w t*Real.cos θ
    simp only [PDELibNextR11.PhysicalTranslations.dipole,
      point_distance hδ ξ t θ,point_re,point_im,hl,Complex.one_re,Complex.one_im,
      zero_mul,one_mul,add_zero]
    field_simp

/-- The inherited 1/π normalization makes the scale mean exactly twice z. -/
theorem coefficient_scale {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (b : Bool) (n : ℕ) (t : ℝ) :
    coefficient δ ξ (jacobi δ ξ 0) b n t =
      if b=true ∧ n=0 then 2*z t else 0 := by
  unfold coefficient PDELibNextR19.ClassicalFourierCalculus.average pullback
  simp_rw [pullback_scale hδ]
  rw [intervalIntegral.integral_const_mul,integral_trig]
  split_ifs
  · field_simp
  · simp

/-- Both translation coefficients, with their exact angular normalization. -/
theorem coefficient_translation (c : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (b : Bool) (n : ℕ) (t : ℝ) :
    coefficient δ ξ (jacobi δ ξ (if c then 1 else 2)) b n t =
      if c=b ∧ n=1 then w t else 0 := by
  unfold coefficient PDELibNextR19.ClassicalFourierCalculus.average pullback
  simp_rw [pullback_translation c hδ,mul_assoc]
  rw [intervalIntegral.integral_const_mul,integral_trig_one_mul]
  split_ifs
  · field_simp
  · simp

end PDELibNextR33.JacobiFourier
