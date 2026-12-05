import PDELibNextR9.Bubble.OrthogonalInverse
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Actual planar area pairing for the constructed translation complement

Original private PDELib proofs, 2026. The R9 logarithmic pairing is identified
with an actual two-dimensional volume integral, with the radial Jacobian and
angular normalization proved explicitly. The chosen cutoff is an annular weight
chi(log(r/delta))/r^2, not an unproved identification with a fixed ball cutoff.
Mathlib's polar-coordinate change of variables is reused with attribution.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR10.PhysicalOrthogonality
open PDELibNextR7.TranslationGreen (w cw)
open PDELibNextR7.TranslationCutoff (source source_continuous source_zero cutoff)
open PDELibNextR9.OrthogonalKernel (pairing)

/-- The actual logarithmic radial coordinate at positive radius. -/
def logRadius (δ r : ℝ) : ℝ := Real.log (r/δ)

def dipole (δ : ℝ) (v : ℝ → ℝ) (z : ℂ) : ℝ :=
  v (logRadius δ ‖z‖)*(z.re/‖z‖)

def cutoffWeight (δ : ℝ) (z : ℂ) : ℝ := cutoff (logRadius δ ‖z‖)/‖z‖^2

def density (δ : ℝ) (v : ℝ → ℝ) (z : ℂ) : ℝ :=
  cutoffWeight δ z*dipole δ w z*dipole δ v z

def radialDensity (δ : ℝ) (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  source (logRadius δ r)*v (logRadius δ r)/r

theorem polar_density (δ : ℝ) (v : ℝ → ℝ) {r θ : ℝ} (hr : 0<r) :
    r*density δ v (Complex.polarCoord.symm (r,θ))=
      radialDensity δ v r*(Real.cos θ)^2 := by
  have hn : ‖Complex.polarCoord.symm (r,θ)‖=r := by
    rw [Complex.norm_polarCoord_symm,abs_of_pos hr]
  have hre : (Complex.polarCoord.symm (r,θ)).re=r*Real.cos θ := by
    rw [Complex.polarCoord_symm_apply]
    simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_mul]
  simp only [density,cutoffWeight,dipole,hn,hre,radialDensity,source]
  field_simp

theorem log_source_supported (v : ℝ → ℝ) :
    Function.support (fun t => source t*v t) ⊆ Ioc (-1:ℝ) 1 := by
  intro t ht
  by_contra h
  have H : 1≤|t| := by
    simp only [mem_Ioc,not_and_or,not_lt,not_le] at h
    rcases h with h|h
    · exact le_trans (by linarith : 1≤-t) (neg_le_abs t)
    · exact le_trans (by linarith : 1≤t) (le_abs_self t)
  exact ht (by simp [source_zero H])

theorem log_integral (v : ℝ → ℝ) : (∫ t, source t*v t)=pairing v := by
  symm
  exact intervalIntegral.integral_eq_integral_of_support_subset (log_source_supported v)

theorem radial_integral {δ : ℝ} (hδ : 0<δ) (v : ℝ → ℝ) :
    (∫ r in Ioi (0:ℝ), radialDensity δ v r)=pairing v := by
  rw [←integral_comp_exp]
  have E (t : ℝ) : Real.exp t • radialDensity δ v (Real.exp t)=
      source (t-Real.log δ)*v (t-Real.log δ) := by
    simp only [radialDensity,logRadius,Real.log_div (Real.exp_ne_zero _) hδ.ne',Real.log_exp,smul_eq_mul]
    field_simp
  simp_rw [E]
  change (∫ x, (fun y => source y*v y) (x-Real.log δ))=pairing v
  rw [integral_sub_right_eq_self (μ:=volume) (fun y : ℝ => source y*v y) (Real.log δ)]
  exact log_integral v

theorem cosine_square_integral : (∫ θ in Ioo (-Real.pi) Real.pi, (Real.cos θ)^2)=Real.pi := by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_cos_sq]
  simp

/-- Genuine planar volume pairing, including the polar r Jacobian and pi factor. -/
theorem area_pairing {δ : ℝ} (hδ : 0<δ) (v : ℝ → ℝ) :
    (∫ z : ℂ, density δ v z)=Real.pi*pairing v := by
  rw [←Complex.integral_comp_polarCoord_symm]
  calc
    _ = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        radialDensity δ v p.1*(Real.cos p.2)^2 := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      exact polar_density δ v hp.1
    _ = (∫ r in Ioi (0:ℝ),radialDensity δ v r)*(∫ θ in Ioo (-Real.pi) Real.pi,(Real.cos θ)^2) :=
      by
        rw [Measure.volume_eq_prod ℝ ℝ]
        exact setIntegral_prod_mul (μ:=volume) (ν:=volume) (radialDensity δ v) (fun θ : ℝ => (Real.cos θ)^2) _ _
    _ = _ := by rw [radial_integral hδ,cosine_square_integral];ring

/-- Translation of the physical center preserves the actual area identity. -/
theorem area_pairing_center {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (v : ℝ → ℝ) :
    (∫ z : ℂ, density δ v (z-ξ))=Real.pi*pairing v := by
  rw [integral_sub_right_eq_self (μ:=volume) (density δ v) ξ]
  exact area_pairing hδ v

/-- Actual planar area orthogonality for the constructed R9 projected response.
Integrability for continuous profiles is independently proved in PhysicalSupport. -/
theorem projected_area_orthogonal {δ T : ℝ} (hδ : 0<δ) (hT : 1≤T) (ξ : ℂ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ z : ℂ, density δ (PDELibNextR9.OrthogonalInverse.projected T g) (z-ξ))=0 := by
  rw [area_pairing_center hδ ξ,PDELibNextR9.OrthogonalInverse.solution_orthogonal hT hg,mul_zero]

end PDELibNextR10.PhysicalOrthogonality
