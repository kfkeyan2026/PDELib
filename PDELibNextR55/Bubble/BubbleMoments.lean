import PDELibNextR36.Bubble.SourceNormDual
import PDELibNextR30.Bubble.JacobiDefectModes
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Genuine full-plane moments of the original bubble and Jacobi modes

Original private PDELib R55 proofs by OpenAI Codex (contributor moments_r55).
The coefficient and all three modes are the accepted physical objects.
Polar integration and real FTC are reused from Mathlib; inherited PDELib,
DifferentialGeometry and Mathlib author/license notices remain applicable.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace PDELibNextR55.BubbleMoments
open PDELibNextR28.EnergyJacobi (coefficient)
open PDELibNextR28.BubbleMomentModes (jacobi)
open PDELibNextR29.SmoothBubbleBasis (jacobi_rational)
open PDELibNextR36.SourceNormDual (profile profile_integrable profile_pos)
open PDELibNextR11.PhysicalTranslations (angular dot angular_integral)
open PDELibNextR12.PhysicalScaleMoments (angular_mean_zero)

private theorem unit_coefficient (z : ℂ) : coefficient 1 0 z=8/(1+‖z‖^2)^2 := by
  simp [coefficient]

private theorem denominator_pos (z : ℂ) : 0 < 1+‖z‖^2 := by positivity

private theorem coefficient_profile_bound (z : ℂ) :
    coefficient 1 0 z ≤ 8*profile z := by
  have hs : 0 < Real.sqrt (1+‖z‖^2) := by positivity
  have hs2 := Real.sq_sqrt (le_of_lt (denominator_pos z))
  have hs1 : 1 ≤ Real.sqrt (1+‖z‖^2) := by
    nlinarith [sq_nonneg ‖z‖]
  rw [unit_coefficient,profile]
  apply (div_le_iff₀ (sq_pos_of_pos (denominator_pos z))).mpr
  have hh : (1+‖z‖^2)^2=(Real.sqrt (1+‖z‖^2))^4 := by rw [show (4:ℕ)=2*2 by rfl,pow_mul,hs2]
  rw [hh]
  field_simp
  nlinarith

private theorem coefficient_norm_profile_bound (z : ℂ) :
    coefficient 1 0 z*‖z‖ ≤ 8*profile z := by
  have hs : 0 < Real.sqrt (1+‖z‖^2) := by positivity
  have hs2 := Real.sq_sqrt (le_of_lt (denominator_pos z))
  have hs1 : ‖z‖ ≤ Real.sqrt (1+‖z‖^2) := by nlinarith [norm_nonneg z]
  rw [unit_coefficient,profile]
  have hh : (1+‖z‖^2)^2=(Real.sqrt (1+‖z‖^2))^4 := by rw [show (4:ℕ)=2*2 by rfl,pow_mul,hs2]
  rw [hh]
  have he : 8/(Real.sqrt (1+‖z‖^2))^4*Real.sqrt (1+‖z‖^2) =
      8*((Real.sqrt (1+‖z‖^2))^3)⁻¹ := by field_simp
  exact (mul_le_mul_of_nonneg_left hs1 (by positivity)).trans_eq he

/-- Actual integrability; these zero moments are not totalized divergent integrals. -/
theorem mode_integrable (i : Fin 3) :
    Integrable (fun z => coefficient 1 0 z*jacobi 1 0 i z) := by
  have hc : Continuous (fun z : ℂ => coefficient 1 0 z) := by
    simp_rw [unit_coefficient]
    exact continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2) (fun z => (sq_pos_of_pos (denominator_pos z)).ne')
  apply (profile_integrable.const_mul 8).mono'
    ((hc.mul (PDELibNextR28.BubbleMomentModes.jacobi_continuous (by norm_num) 0 i)).aestronglyMeasurable)
  filter_upwards [] with z
  change ‖coefficient 1 0 z*jacobi 1 0 i z‖ ≤ 8*profile z
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤coefficient 1 0 z by rw [unit_coefficient]; positivity)]
  exact (mul_le_mul_of_nonneg_left
    (PDELibNextR28.BubbleMomentDomain.jacobi_abs_le (by norm_num) 0 i z)
    (by rw [unit_coefficient]; positivity)).trans (by simpa using coefficient_profile_bound z)

/-- The actual linear spatial Taylor density is integrable for each original mode. -/
theorem linear_mode_integrable (g : ℂ →L[ℝ] ℝ) (i : Fin 3) :
    Integrable (fun z => coefficient 1 0 z*g z*jacobi 1 0 i z) := by
  have hc : Continuous (fun z : ℂ => coefficient 1 0 z) := by
    simp_rw [unit_coefficient]
    exact continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2) (fun z => (sq_pos_of_pos (denominator_pos z)).ne')
  apply (profile_integrable.const_mul (8*‖g‖)).mono'
    (((hc.mul g.continuous).mul
      (PDELibNextR28.BubbleMomentModes.jacobi_continuous (by norm_num) 0 i)).aestronglyMeasurable)
  filter_upwards [] with z
  have hb := PDELibNextR28.BubbleMomentDomain.jacobi_abs_le (by norm_num : (0:ℝ)<1) 0 i z
  have hg : |g z| ≤ ‖g‖*‖z‖ := by simpa only [Real.norm_eq_abs] using g.le_opNorm z
  have hp : 0≤coefficient 1 0 z := by rw [unit_coefficient]; positivity
  calc
    ‖coefficient 1 0 z*g z*jacobi 1 0 i z‖ = coefficient 1 0 z* |g z| * |jacobi 1 0 i z| := by
      simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
    _ ≤ coefficient 1 0 z*(‖g‖*‖z‖)*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hg hp) hb (abs_nonneg _) (by positivity)
    _ = ‖g‖*(coefficient 1 0 z*‖z‖) := by ring
    _ ≤ ‖g‖*(8*profile z) := mul_le_mul_of_nonneg_left (coefficient_norm_profile_bound z) (norm_nonneg _)
    _ = (8*‖g‖)*profile z := by ring

private def radialOne (r : ℝ) := r/(1+r^2)^3
private def radialThree (r : ℝ) := r^3/(1+r^2)^3
private def primitiveOne (r : ℝ) := -(1/4:ℝ)*(1+r^2)⁻¹^2
private def primitiveThree (r : ℝ) := -(1/2:ℝ)*(1+r^2)⁻¹+(1/4:ℝ)*(1+r^2)⁻¹^2

private theorem primitiveOne_deriv (r : ℝ) :
    HasDerivAt primitiveOne (radialOne r) r := by
  have hn : (1:ℝ)+r^2≠0 := by positivity
  convert ((((hasDerivAt_id r).pow 2).const_add 1).inv hn).pow 2 |>.const_mul (-(1/4:ℝ)) using 1
  · rfl
  · dsimp [radialOne]; field_simp; ring

private theorem primitiveThree_deriv (r : ℝ) :
    HasDerivAt primitiveThree (radialThree r) r := by
  have hn : (1:ℝ)+r^2≠0 := by positivity
  have h := (((hasDerivAt_id r).pow 2).const_add 1).inv hn
  convert (h.const_mul (-(1/2:ℝ))).add ((h.pow 2).const_mul (1/4:ℝ)) using 1
  · rfl
  · dsimp [radialThree]; field_simp; ring

private theorem inverse_quadratic_limit :
    Tendsto (fun r : ℝ => (1+r^2)⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : (2:ℕ)≠0))

private theorem primitiveOne_limit : Tendsto primitiveOne atTop (𝓝 0) := by
  unfold primitiveOne
  simpa only [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] using
    (inverse_quadratic_limit.pow 2).const_mul (-(1/4:ℝ))
private theorem primitiveThree_limit : Tendsto primitiveThree atTop (𝓝 0) := by
  unfold primitiveThree
  simpa only [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,add_zero] using
    (inverse_quadratic_limit.const_mul (-(1/2:ℝ))).add
      ((inverse_quadratic_limit.pow 2).const_mul (1/4:ℝ))

private theorem radialOne_integrable : IntegrableOn radialOne (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun r _ => primitiveOne_deriv r)
    (fun r hr => by have hr0 : 0 < r := hr; unfold radialOne; positivity) primitiveOne_limit
private theorem radialThree_integrable : IntegrableOn radialThree (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun r _ => primitiveThree_deriv r)
    (fun r hr => by have hr0 : 0 < r := hr; unfold radialThree; positivity) primitiveThree_limit

private theorem radialOne_integral : (∫r in Ioi (0:ℝ),radialOne r) = (1/4:ℝ) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => primitiveOne_deriv r)
    radialOne_integrable primitiveOne_limit]
  norm_num [primitiveOne]
private theorem radialThree_integral : (∫r in Ioi (0:ℝ),radialThree r) = (1/4:ℝ) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => primitiveThree_deriv r)
    radialThree_integrable primitiveThree_limit]
  norm_num [primitiveThree]

private theorem polar_norm {r θ : ℝ} (hr : 0<r) :
    ‖Complex.polarCoord.symm (r,θ)‖=r := by
  rw [Complex.norm_polarCoord_symm,abs_of_pos hr]
private theorem polar_re (r θ : ℝ) :
    (Complex.polarCoord.symm (r,θ)).re=r*Real.cos θ := by
  rw [Complex.polarCoord_symm_apply]
  simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_mul]
private theorem polar_im (r θ : ℝ) :
    (Complex.polarCoord.symm (r,θ)).im=r*Real.sin θ := by
  rw [Complex.polarCoord_symm_apply]
  simp only [Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,zero_mul,zero_add]

private theorem plane_integral_factor (f : ℂ → ℝ) (R A : ℝ → ℝ)
    (hf : ∀r θ,0<r → r*f (Complex.polarCoord.symm (r,θ))=R r*A θ) :
    (∫z,f z)=(∫r in Ioi (0:ℝ),R r)*(∫θ in Ioo (-Real.pi) Real.pi,A θ) := by
  rw [←Complex.integral_comp_polarCoord_symm]
  calc
    _ = ∫p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,R p.1*A p.2 := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      exact hf p.1 p.2 hp.1
    _ = _ := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact setIntegral_prod_mul (μ:=volume) (ν:=volume) R A _ _

private theorem unit_mode_zero (z : ℂ) : jacobi 1 0 0 z=(‖z‖^2-1)/(1+‖z‖^2) := by
  simpa using jacobi_rational (by norm_num : (0:ℝ)<1) 0 0 z
private theorem unit_mode_one (z : ℂ) : jacobi 1 0 1 z=2*z.re/(1+‖z‖^2) := by
  simpa using jacobi_rational (by norm_num : (0:ℝ)<1) 0 1 z
private theorem unit_mode_two (z : ℂ) : jacobi 1 0 2 z=2*z.im/(1+‖z‖^2) := by
  simpa using jacobi_rational (by norm_num : (0:ℝ)<1) 0 2 z

private theorem mode_integral_zero :
    (∫z : ℂ,coefficient 1 0 z*jacobi 1 0 0 z)=0 := by
  rw [plane_integral_factor _ (fun r => 8*(radialThree r-radialOne r)) (fun _ => 1)]
  · rw [integral_const_mul,integral_sub radialThree_integrable radialOne_integrable,
      radialThree_integral,radialOne_integral,sub_self,mul_zero,zero_mul]
  · intro r θ hr
    rw [unit_coefficient,unit_mode_zero]
    simp only [polar_norm hr,mul_one,
      radialThree,radialOne]
    field_simp

private theorem mode_integral_one :
    (∫z : ℂ,coefficient 1 0 z*jacobi 1 0 1 z)=0 := by
  rw [plane_integral_factor _ (fun r => 16*r^2/(1+r^2)^3) (angular 1)]
  · rw [angular_mean_zero,mul_zero]
  · intro r θ hr
    rw [unit_coefficient,unit_mode_one]
    simp only [
      polar_norm hr,polar_re,angular,Complex.one_re,Complex.one_im,one_mul,zero_mul,add_zero]
    field_simp
    ring

private theorem mode_integral_two :
    (∫z : ℂ,coefficient 1 0 z*jacobi 1 0 2 z)=0 := by
  rw [plane_integral_factor _ (fun r => 16*r^2/(1+r^2)^3) (angular Complex.I)]
  · rw [angular_mean_zero,mul_zero]
  · intro r θ hr
    rw [unit_coefficient,unit_mode_two]
    simp only [
      polar_norm hr,polar_im,angular,Complex.I_re,Complex.I_im,one_mul,zero_mul,zero_add]
    field_simp
    ring

/-- All three original bubble/Jacobi zeroth moments vanish on the whole plane. -/
theorem mode_integral (i : Fin 3) :
    (∫z : ℂ,coefficient 1 0 z*jacobi 1 0 i z)=0 := by
  fin_cases i
  · exact mode_integral_zero
  · exact mode_integral_one
  · exact mode_integral_two

private theorem linear_coordinates (g : ℂ →L[ℝ] ℝ) (z : ℂ) :
    g z=z.re*g 1+z.im*g Complex.I := by
  have hz : z=z.re • (1:ℂ)+z.im • Complex.I := by
    apply Complex.ext <;> simp
  calc
    g z = g (z.re • (1:ℂ)+z.im • Complex.I) := congrArg g hz
    _ = _ := by rw [map_add,map_smul,map_smul];rfl

private def gradientDirection (g : ℂ →L[ℝ] ℝ) : ℂ := ⟨g 1,g Complex.I⟩

private theorem linear_polar (g : ℂ →L[ℝ] ℝ) (r θ : ℝ) :
    g (Complex.polarCoord.symm (r,θ))=r*angular (gradientDirection g) θ := by
  rw [linear_coordinates,polar_re,polar_im]
  simp only [gradientDirection,angular]
  ring

private theorem linear_mode_integral_zero (g : ℂ →L[ℝ] ℝ) :
    (∫z : ℂ,coefficient 1 0 z*g z*jacobi 1 0 0 z)=0 := by
  rw [plane_integral_factor _ (fun r => 8*r^2*(r^2-1)/(1+r^2)^3)
    (angular (gradientDirection g))]
  · rw [angular_mean_zero,mul_zero]
  · intro r θ hr
    rw [unit_coefficient,unit_mode_zero,linear_polar]
    simp only [polar_norm hr]
    field_simp

private theorem linear_mode_integral_one (g : ℂ →L[ℝ] ℝ) :
    (∫z : ℂ,coefficient 1 0 z*g z*jacobi 1 0 1 z)=4*Real.pi*g 1 := by
  rw [plane_integral_factor _ (fun r => 16*radialThree r)
    (fun θ => angular (gradientDirection g) θ*angular 1 θ)]
  · rw [integral_const_mul,radialThree_integral,angular_integral]
    simp only [dot,gradientDirection,Complex.one_re,Complex.one_im,mul_one,mul_zero,add_zero]
    ring
  · intro r θ hr
    rw [unit_coefficient,unit_mode_one,linear_polar]
    simp only [
      polar_norm hr,polar_re,angular,Complex.one_re,Complex.one_im,one_mul,zero_mul,add_zero,
      radialThree]
    field_simp
    ring

private theorem linear_mode_integral_two (g : ℂ →L[ℝ] ℝ) :
    (∫z : ℂ,coefficient 1 0 z*g z*jacobi 1 0 2 z)=4*Real.pi*g Complex.I := by
  rw [plane_integral_factor _ (fun r => 16*radialThree r)
    (fun θ => angular (gradientDirection g) θ*angular Complex.I θ)]
  · rw [integral_const_mul,radialThree_integral,angular_integral]
    simp only [dot,gradientDirection,Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add]
    ring
  · intro r θ hr
    rw [unit_coefficient,unit_mode_two,linear_polar]
    simp only [
      polar_norm hr,polar_im,angular,Complex.I_re,Complex.I_im,one_mul,zero_mul,zero_add,
      radialThree]
    field_simp
    ring

/-- Exact spatial first moments. The dilation row is zero and each translation
row has the original normalization `4π`; no Robin-gradient replacement occurs. -/
theorem linear_mode_integral (g : ℂ →L[ℝ] ℝ) (i : Fin 3) :
    (∫z : ℂ,coefficient 1 0 z*g z*jacobi 1 0 i z)=
      ![0,4*Real.pi*g 1,4*Real.pi*g Complex.I] i := by
  fin_cases i
  · exact linear_mode_integral_zero g
  · exact linear_mode_integral_one g
  · exact linear_mode_integral_two g

end PDELibNextR55.BubbleMoments
