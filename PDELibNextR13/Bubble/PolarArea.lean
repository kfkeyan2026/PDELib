import PDELibNextR13.Bubble.PolarSupport
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Genuine translated logarithmic-polar area change

Original private PDELib R13 proofs, 2026. The actual plane-volume integral of a
continuous compactly supported density is changed to logarithmic radial and
angular integrals, with its squared-radius Jacobian. Polar integrability is
proved separately before Fubini; the identity is not an assumed PDE premise.
Mathlib's polar and exponential substitution theorems are reused with inherited
authorship and notices. Personal research use only.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR13.PolarArea
open PDELibNextR13.PolarDifferential

def polarDensity (ξ : ℂ) (F : ℂ → ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1*F (ξ+Complex.polarCoord.symm z)

theorem polarDensity_continuous (ξ : ℂ) {F : ℂ → ℝ} (hF : Continuous F) :
    Continuous (polarDensity ξ F) := by
  unfold polarDensity
  have hp : Continuous (fun z : ℝ × ℝ => Complex.polarCoord.symm z) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  exact continuous_fst.mul (hF.comp (continuous_const.add hp))

/-- True polar integrability follows from genuine compact physical support. -/
theorem polarDensity_integrable (ξ : ℂ) {F : ℂ → ℝ}
    (hF : Continuous F) (hs : HasCompactSupport F) :
    IntegrableOn (polarDensity ξ F) (Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
  obtain ⟨R,hR,hsub⟩ := hs.isBounded.subset_closedBall_lt 0 ξ
  let K : Set (ℝ × ℝ) := Icc (0,-Real.pi) (R,Real.pi)
  have hc : IntegrableOn (polarDensity ξ F) K :=
    (polarDensity_continuous ξ hF).continuousOn.integrableOn_compact isCompact_Icc
  have hi₀ : Integrable (K.indicator (polarDensity ξ F)) :=
    (integrable_indicator_iff (isCompact_Icc.measurableSet : MeasurableSet K)).mpr hc
  have hi : IntegrableOn (K.indicator (polarDensity ξ F))
      (Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := hi₀.integrableOn
  apply hi.congr_fun _ (measurableSet_Ioi.prod measurableSet_Ioo)
  intro z hz
  by_cases hK : z∈K
  · exact indicator_of_mem hK _
  · rw [indicator_of_notMem hK]
    have hrad : R<z.1 := by
      by_contra H
      exact hK ⟨⟨hz.1.le,hz.2.1.le⟩,⟨le_of_not_gt H,hz.2.2.le⟩⟩
    have hfzero : F (ξ+Complex.polarCoord.symm z)=0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have B := hsub hm
      simp only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,
        Complex.norm_polarCoord_symm,abs_of_pos (show 0<z.1 from hz.1)] at B
      linarith
    simp only [polarDensity,hfzero,mul_zero]

theorem point_polar (δ : ℝ) (ξ : ℂ) (t θ : ℝ) :
    point δ ξ t θ=ξ+Complex.polarCoord.symm (δ*Real.exp t,θ) := by
  simp only [point,ray,Complex.polarCoord_symm_apply,Complex.real_smul,Complex.ofReal_mul]
  ring

/-- The exact radial exponential substitution, including an arbitrary scale. -/
theorem radial_log_integral {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (F : ℂ → ℝ) (θ : ℝ) :
    (∫ r in Ioi (0:ℝ), polarDensity ξ F (r,θ))=
      ∫ t : ℝ, (δ*Real.exp t)^2*F (point δ ξ t θ) := by
  rw [←integral_comp_exp]
  have E (s : ℝ) : Real.exp s • polarDensity ξ F (Real.exp s,θ)=
      (δ*Real.exp (s-Real.log δ))^2*F (point δ ξ (s-Real.log δ) θ) := by
    have A : δ*Real.exp (s-Real.log δ)=Real.exp s := by
      rw [Real.exp_sub,Real.exp_log hδ]
      field_simp
    rw [point_polar,A]
    simp only [polarDensity,smul_eq_mul,pow_two]
    ring
  simp_rw [E]
  exact integral_sub_right_eq_self (μ:=volume)
    (fun t => (δ*Real.exp t)^2*F (point δ ξ t θ)) (Real.log δ)

/-- Actual plane-volume change of variables for every continuous compact
physical density. The two radial and angular integrations are justified by
proved polar integrability, rather than an uninterpreted area axiom. -/
theorem log_polar_area {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {F : ℂ → ℝ}
    (hF : Continuous F) (hs : HasCompactSupport F) :
    (∫ x : ℂ, F x)=∫ θ in Ioo (-Real.pi) Real.pi,
      ∫ t : ℝ, (δ*Real.exp t)^2*F (point δ ξ t θ) := by
  have hp := polarDensity_integrable ξ hF hs
  have hp' : Integrable (fun z : ℝ × ℝ => polarDensity ξ F z)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    simpa only [Measure.prod_restrict,←Measure.volume_eq_prod,IntegrableOn] using hp
  calc
    (∫ x : ℂ, F x) = ∫ x : ℂ, F (ξ+x) :=
      (integral_add_left_eq_self (μ:=volume) F ξ).symm
    _ = ∫ z in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, polarDensity ξ F z := by
      simpa only [polarDensity,smul_eq_mul,polarCoord] using
        (Complex.integral_comp_polarCoord_symm (fun x => F (ξ+x))).symm
    _ = ∫ r in Ioi (0:ℝ), ∫ θ in Ioo (-Real.pi) Real.pi, polarDensity ξ F (r,θ) := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod _ hp
    _ = ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Ioi (0:ℝ), polarDensity ξ F (r,θ) :=
      integral_integral_swap hp'
    _ = _ := by simp_rw [radial_log_integral hδ]

end PDELibNextR13.PolarArea
