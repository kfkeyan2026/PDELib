import PDELibNextR31.Bubble.LogCutoffEnergy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Genuine planar radial tail integration for logarithmic Jacobi errors

Original private PDELib R36 proofs by OpenAI Codex (contributor log_defect_r36).
Mathlib's actual polar-coordinate integral, the real Haar Jacobian and the
improper inverse-square integral are used. This is an integral on the plane,
not an assumed tail estimate. Retain inherited Mathlib/PDELib author notices.
Personal research use only; no external publication or transmission.
-/
noncomputable section
open Set MeasureTheory
namespace PDELibNextR36.LogDefectL1Radial

/-- Polar integration of an actual radial scalar field, including translation. -/
theorem integral_radial (f : ℝ → ℝ) (ξ : ℂ) :
    (∫z : ℂ,f ‖z-ξ‖)=2*Real.pi*(∫r in Ioi (0:ℝ),r*f r) := by
  rw [integral_sub_right_eq_self (μ:=volume) (fun z : ℂ => f ‖z‖) ξ,
    ←Complex.integral_comp_polarCoord_symm]
  calc
    _ = ∫p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,(p.1*f p.1)*(1:ℝ) := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      simp only [Complex.norm_polarCoord_symm,abs_of_pos (show 0<p.1 from hp.1),smul_eq_mul,mul_one]
    _ = (∫r in Ioi (0:ℝ),r*f r)*(∫θ in Ioo (-Real.pi) Real.pi,(1:ℝ)) := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact setIntegral_prod_mul (μ:=volume) (ν:=volume) (fun r : ℝ => r*f r)
        (fun _ : ℝ => (1:ℝ)) _ _
    _ = _ := by
      have h : (∫_θ in Ioo (-Real.pi) Real.pi,(1:ℝ))=2*Real.pi := by
        rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        simp; ring
      rw [h,mul_comm]

/-- The inverse-cubic radius tail outside a genuinely positive inner radius. -/
def tail (a : ℝ) (ξ z : ℂ) : ℝ := (Ici a).indicator (fun r : ℝ => r⁻¹^3) ‖z-ξ‖

theorem tail_nonneg (a : ℝ) (ξ z : ℂ) : 0≤tail a ξ z := by
  unfold tail
  by_cases h : ‖z-ξ‖∈Ici a
  · rw [Set.indicator_of_mem h]; positivity
  · rw [Set.indicator_of_notMem h]

/-- Exact actual area integral; the radial Jacobian lowers inverse cubic to square. -/
theorem tail_integral {a : ℝ} (ha : 0<a) (ξ : ℂ) :
    (∫z,tail a ξ z)=2*Real.pi/a := by
  change (∫z : ℂ,(Ici a).indicator (fun r : ℝ => r⁻¹^3) ‖z-ξ‖)=_
  rw [integral_radial]
  have hfun : (fun r : ℝ => r*(Ici a).indicator (fun s : ℝ=>s⁻¹^3) r)=
      (Ici a).indicator (fun r : ℝ=>r⁻¹^2) := by
    funext r
    by_cases hr : r∈Ici a
    · rw [Set.indicator_of_mem hr,Set.indicator_of_mem hr]
      have hp : r≠0 := (ha.trans_le hr).ne'
      field_simp
    · simp only [Set.indicator_of_notMem hr,mul_zero]
  rw [hfun,setIntegral_indicator measurableSet_Ici]
  have hi : Ioi (0:ℝ) ∩ Ici a=Ici a := inter_eq_right.mpr (fun r hr => ha.trans_le hr)
  rw [hi,integral_Ici_eq_integral_Ioi]
  have he : (fun r : ℝ=>r⁻¹^2)=(fun r : ℝ=>r^(-2:ℝ)) := by
    funext r
    rw [Real.rpow_neg_eq_inv_rpow,Real.rpow_two]
  rw [he,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) ha]
  norm_num
  rw [Real.rpow_neg_one]
  ring

theorem tail_integrable {a : ℝ} (ha : 0<a) (ξ : ℂ) : Integrable (tail a ξ) := by
  by_contra h
  have hz := integral_undef h
  rw [tail_integral ha] at hz
  have hp : 0<2*Real.pi/a := by positivity
  linarith

end PDELibNextR36.LogDefectL1Radial
