import PDELibNextR31.Bubble.LogCutoff
import PDELibNextR29.Bubble.CompactEnergy
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact planar logarithmic cutoff energy

Original private PDELib R31 proofs by OpenAI Codex (contributor log_cutoff_r31).
The actual Frechet derivative is squared in the two Cartesian directions;
Mathlib's polar-coordinate and exponential substitutions give the exact
inverse-logarithmic-width Dirichlet energy. Positivity follows from the
nonzero genuine compact smooth cutoff, not an assumed energy formula.
Mathlib contributors and inherited PDELib/DifferentialGeometry credits retained.
Personal research use only; no publication or external transmission.
-/
noncomputable section
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid NormedSpace.toModule UniformSpace.toTopologicalSpace PseudoMetricSpace.toUniformSpace NormedAlgebra.toNormedSpace
open Set MeasureTheory InnerProductSpace
namespace PDELibNextR31.LogCutoffEnergy
open LogCutoff
open PDELibNextR28.EnergyLocal (energyDensity directional)

/-- A single actual transition profile; no adjustable estimate is hidden here. -/
def profile (t : ℝ) : ℝ := (deriv Real.smoothTransition (1-t))^2

def radial (a T r : ℝ) : ℝ := profile ((Real.log r-Real.log a)/T)/(T^2*r^2)

def energyConstant : ℝ := 2*Real.pi*∫ t, profile t

/-- Actual Cartesian gradient density, including the centre. -/
theorem density_eq {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ z : ℂ) :
    energyDensity (cutoff a T ξ) z=radial a T ‖z-ξ‖ := by
  by_cases hz : z=ξ
  · subst z
    rw [show energyDensity (cutoff a T ξ) ξ=0 by
      simp only [energyDensity,directional,cutoff_fderiv_zero_inner ha hT ξ ξ (by simpa using ha),zero_apply,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero]]
    simp [radial]
  · have hn : ‖z-ξ‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
    rw [energyDensity,directional,directional,cutoff_fderiv_apply ha hT ξ z 1 hz,
      cutoff_fderiv_apply ha hT ξ z Complex.I hz,argument_eq ha hT ξ z hz]
    have h1 : inner ℝ (z-ξ) (1:ℂ)=(z-ξ).re := by
      simp [real_inner_eq_re_inner,RCLike.inner_apply]
    have hI : inner ℝ (z-ξ) Complex.I=(z-ξ).im := by
      simp [real_inner_eq_re_inner,RCLike.inner_apply]
      ring
    rw [h1,hI]
    unfold radial profile
    have hs : ‖z-ξ‖^2=(z-ξ).re^2+(z-ξ).im^2 := by
      rw [Complex.sq_norm]
      simp only [Complex.normSq_apply,pow_two]
    field_simp
    nlinarith [hs]

/-- Polar radial integration, with its actual r Jacobian. -/
theorem radial_integral {a T : ℝ} (_ha : 0<a) (hT : 0<T) :
    (∫ r in Ioi (0:ℝ), r*radial a T r)=(∫ t,profile t)/T := by
  rw [←integral_comp_exp]
  have he (t : ℝ) : Real.exp t • (Real.exp t*radial a T (Real.exp t))=
      (1/T^2)*profile ((t-Real.log a)/T) := by
    simp only [radial,Real.log_exp,smul_eq_mul]
    field_simp
  simp_rw [he]
  rw [integral_const_mul]
  have hs : (∫ t,profile ((t-Real.log a)/T))=T*∫ t,profile t := by
    change (∫ t,(fun s => profile (s/T)) (t-Real.log a))=_
    rw [integral_sub_right_eq_self (μ:=volume) (fun s : ℝ => profile (s/T)) (Real.log a),
      Measure.integral_comp_div,abs_of_pos hT,smul_eq_mul]
  rw [hs]
  field_simp

/-- Exact energy for the original moving centre and both physical radii. -/
theorem energy_eq {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ : ℂ) :
    (∫ z,energyDensity (cutoff a T ξ) z)=energyConstant/T := by
  simp_rw [density_eq ha hT ξ]
  rw [integral_sub_right_eq_self (μ:=volume) (fun z : ℂ => radial a T ‖z‖) ξ,
    ←Complex.integral_comp_polarCoord_symm]
  calc
    _ = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (p.1*radial a T p.1)*(1:ℝ) := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      simp only [Complex.norm_polarCoord_symm,abs_of_pos (show 0<p.1 from hp.1),smul_eq_mul,mul_one]
    _ = (∫ r in Ioi (0:ℝ),r*radial a T r)*(∫ θ in Ioo (-Real.pi) Real.pi,(1:ℝ)) := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact setIntegral_prod_mul (μ:=volume) (ν:=volume) (fun r : ℝ => r*radial a T r)
        (fun _ : ℝ => (1:ℝ)) _ _
    _ = energyConstant/T := by
      rw [radial_integral ha hT]
      have hi : (∫ _θ in Ioo (-Real.pi) Real.pi,(1:ℝ))=2*Real.pi := by
        rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        simp; ring
      rw [hi]
      unfold energyConstant
      ring

theorem energy_integrable {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ : ℂ) :
    Integrable (energyDensity (cutoff a T ξ)) :=
  PDELibNextR29.CompactEnergy.energy_integrable (cutoff_smooth ha hT ξ 2) (cutoff_compact ha hT ξ)

/-- The common energy constant is strictly positive for the actual nonzero cutoff. -/
theorem energyConstant_pos : 0<energyConstant := by
  have hn : cutoff 1 1 (0:ℂ)≠0 := by
    intro h
    have hh := congrFun h 0
    simp at hh
  have hp := PDELibNextR29.CompactEnergy.energy_pos
    (cutoff_smooth (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1) 0 2)
    (cutoff_compact (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1) 0) hn
  simpa only [energy_eq (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1),div_one] using hp

/-- The real transition integral used in the constant is genuinely integrable. -/
theorem profile_integrable : Integrable profile := by
  by_contra hn
  have hz := integral_undef hn
  have hp := energyConstant_pos
  simp only [energyConstant,hz,mul_zero] at hp
  exact lt_irrefl 0 hp

end PDELibNextR31.LogCutoffEnergy
