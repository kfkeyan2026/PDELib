import PDELibNextR36.Bubble.SourceNorm
import PDELibNextR30.Bubble.EnergyScaling
import PDELibNextR31.Bubble.LogJacobi
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Actual scale-independent source duality for compact physical tests

Original private PDELib R36 proofs by OpenAI Codex (contributor source_norm_r36).
The reciprocal of the original cubic source weight is genuinely integrable;
its whole-plane mass is one fixed positive profile integral, independent of
scale and centre. This yields the physical source/test pairing bound.
Integrability reuses Mathlib JapaneseBracket (Moritz Doll, Apache-2.0), and
area scaling reuses accepted PDELib R30. Preserve all inherited notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set MeasureTheory
namespace PDELibNextR36.SourceNormDual
open PDELibNextR7.MovingProjection
open SourceNorm
open PDELibNextR34.WeakRescaling (affine affine_inverse)

/-- The actual reciprocal unit-scale source weight. -/
def profile (z : ℂ) : ℝ := ((Real.sqrt (1+‖z‖^2))^3)⁻¹

theorem profile_eq_rpow (z : ℂ) : profile z=(1+‖z‖^2)^(-(3:ℝ)/2) := by
  have h : 0≤1+‖z‖^2 := by positivity
  rw [profile,Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul h,←Real.rpow_neg h]
  norm_num

theorem profile_continuous : Continuous profile := by
  unfold profile
  have h : Continuous (fun z : ℂ => (Real.sqrt (1+‖z‖^2))^3) := by fun_prop
  exact h.inv₀ (fun z => (show 0<(Real.sqrt (1+‖z‖^2))^3 by positivity).ne')

theorem profile_pos (z : ℂ) : 0<profile z := by unfold profile; positivity

theorem profile_integrable : Integrable profile := by
  have h := integrable_rpow_neg_one_add_norm_sq (E:=ℂ) (μ:=volume) (r:=3)
    (by norm_num : (Module.finrank ℝ ℂ : ℝ)<3)
  simpa only [←profile_eq_rpow] using h

/-- A fixed finite positive number obtained from the genuine unit profile. -/
def mass : ℝ := ∫z,profile z

theorem mass_pos : 0<mass :=
  integral_pos_of_integrable_nonneg_ne_zero profile_continuous profile_integrable
    (fun z => (profile_pos z).le) (profile_pos 0).ne'

/-- Exact scaling of the reciprocal original weight. -/
theorem inverse_weight {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) :
    (sourceWeight (δ^2) ξ z)⁻¹=δ⁻¹^2*profile (δ⁻¹ • (z-ξ)) := by
  have h := PDELibNextR35.SourceWeightBlowup.weight_affine hδ ξ (δ⁻¹ • (z-ξ))
  rw [affine_inverse hδ] at h
  rw [h,mul_inv,inv_pow]
  rfl

theorem inverse_weight_integrable {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    Integrable (fun z => (sourceWeight (δ^2) ξ z)⁻¹) := by
  simp_rw [inverse_weight hδ ξ]
  exact ((profile_integrable.comp_smul (inv_ne_zero hδ.ne')).comp_sub_right ξ).const_mul _

/-- The actual two-dimensional area Jacobian cancels the inverse-square
profile scaling, so the reciprocal source-weight mass is universal. -/
theorem inverse_weight_integral {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    (∫z,(sourceWeight (δ^2) ξ z)⁻¹)=mass := by
  simp_rw [inverse_weight hδ ξ]
  exact PDELibNextR30.EnergyScaling.integral_rescaled_density hδ ξ profile

/-- The compact physical test pairing is genuinely integrable. -/
theorem pairing_integrable {F φ : ℂ → ℝ}
    (hF : Continuous F) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun z => F z*φ z) :=
  (hF.mul hφ).integrable_of_hasCompactSupport hc.mul_left

/-- A source bound is needed only on the actual support of the physical test. -/
theorem pairing_bound {δ S : ℝ} (hδ : 0<δ) (ξ : ℂ) (hS : 0≤S)
    {F φ : ℂ → ℝ} (hF : Continuous F) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hφb : ∀z,|φ z|≤1)
    (hsource : ∀z∈tsupport φ,sourceWeight (δ^2) ξ z*|F z|≤S) :
    |∫z,F z*φ z|≤mass*S := by
  have hi := pairing_integrable hF hφ hc
  have hg := (inverse_weight_integrable hδ ξ).const_mul S
  have hb (z : ℂ) : |F z*φ z|≤S*(sourceWeight (δ^2) ξ z)⁻¹ := by
    have hwp := weight_pos hδ ξ z
    by_cases hz : φ z=0
    · rw [hz,mul_zero,abs_zero]
      positivity
    · have ht : z∈tsupport φ := subset_tsupport φ hz
      have hsrc := hsource z ht
      have hp := weight_pos hδ ξ z
      have hdiv : |F z|≤S/sourceWeight (δ^2) ξ z :=
        (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hsrc)
      calc
        _ = |F z| * |φ z| := abs_mul _ _
        _ ≤ |F z| * 1 := mul_le_mul_of_nonneg_left (hφb z) (abs_nonneg _)
        _ ≤ S*(sourceWeight (δ^2) ξ z)⁻¹ := by simpa only [mul_one,div_eq_mul_inv] using hdiv
  calc
    _ ≤ ∫z,|F z*φ z| := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z => F z*φ z)
    _ ≤ ∫z,S*(sourceWeight (δ^2) ξ z)⁻¹ := integral_mono hi.norm hg (fun z => by simpa only [Real.norm_eq_abs] using hb z)
    _ = mass*S := by rw [integral_const_mul,inverse_weight_integral hδ ξ]; ring

/-- All genuine logarithmic Jacobi tests have magnitude at most one. -/
theorem log_basis_abs_le {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) (z : ℂ) :
    |PDELibNextR31.LogJacobi.basis δ T ξ i z|≤1 := by
  rw [PDELibNextR31.LogJacobi.basis,PDELibNextR31.LogJacobi.cutoff,abs_mul,
    abs_of_nonneg (PDELibNextR31.LogCutoff.cutoff_nonneg _ _ _ _)]
  exact (mul_le_mul (PDELibNextR31.LogCutoff.cutoff_le_one _ _ _ _)
    (PDELibNextR28.BubbleMomentDomain.jacobi_abs_le hδ ξ i z)
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- Genuine original-domain sources pair uniformly with every supported
logarithmic physical Jacobi test, independently of scale, centre and width. -/
theorem log_basis_pairing_bound (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (f : C(closure D.region,ℝ))
    (hball : Metric.closedBall ξ ((δ*Real.exp 1)*Real.exp T) ⊆ D.region) (i : Fin 3) :
    |∫z,PDELibNextR25.DomainContinuousExtension.extend D f z*
      PDELibNextR31.LogJacobi.basis δ T ξ i z|≤mass*sourceNorm D hδ ξ f := by
  apply pairing_bound hδ ξ (sourceNorm_nonneg D hδ ξ f)
    (PDELibNextR25.DomainContinuousExtension.extend D f).continuous
    (PDELibNextR31.LogJacobi.basis_smooth hδ hT ξ i 2).continuous
    (PDELibNextR31.LogJacobi.basis_compact hδ hT ξ i) (log_basis_abs_le hδ ξ i)
  intro z hz
  have hzD : z∈closure D.region := subset_closure (hball (PDELibNextR31.LogJacobi.basis_tsupport hδ hT ξ i hz))
  have he := PDELibNextR25.DomainContinuousExtension.extend_apply D f ⟨z,hzD⟩
  change PDELibNextR25.DomainContinuousExtension.extend D f z=f ⟨z,hzD⟩ at he
  rw [he]
  exact weighted_pointwise D hδ ξ f ⟨z,hzD⟩

end PDELibNextR36.SourceNormDual
