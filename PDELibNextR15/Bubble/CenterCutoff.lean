import PDELibNextR14.Bubble.PhysicalWeakGeometry
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Actual smooth center cutoffs and uniform derivative scaling

Original private PDELib R15 proofs by OpenAI Codex, 2026. A fixed genuine smooth
bump is rescaled and translated. Its compact derivative bounds are constructed
from Mathlib and transported by actual differentiation; no assumed cutoff or
center-removability statement is introduced. Inherited PDELib and Mathlib
sources/authors are acknowledged. For the commissioning researcher's private use.
-/
noncomputable section
open Real Set Filter Topology InnerProductSpace
open scoped ContDiff
namespace PDELibNextR15.CenterCutoff

/-- Fixed smooth bump with a unit plateau and support radius two. -/
def base : ContDiffBump (0:ℂ) := ⟨1,2,by norm_num,by norm_num⟩

/-- The actual translated/scaled cutoff. -/
def cutoff (ε : ℝ) (ξ x : ℂ) : ℝ := base (ε⁻¹ • (x-ξ))

theorem cutoff_contDiff (ε : ℝ) (ξ : ℂ) : ContDiff ℝ 2 (cutoff ε ξ) := by
  have H : ContDiff ℝ 2 (fun x : ℂ => ε⁻¹ • (x-ξ)) := by fun_prop
  exact base.contDiff.comp H

theorem cutoff_continuous (ε : ℝ) (ξ : ℂ) : Continuous (cutoff ε ξ) :=
  (cutoff_contDiff ε ξ).continuous

theorem cutoff_nonneg (ε : ℝ) (ξ x : ℂ) : 0≤cutoff ε ξ x := base.nonneg

theorem cutoff_le_one (ε : ℝ) (ξ x : ℂ) : cutoff ε ξ x≤1 := base.le_one

theorem cutoff_one {ε : ℝ} (hε : 0<ε) (ξ : ℂ) {x : ℂ}
    (hx : x∈Metric.closedBall ξ ε) : cutoff ε ξ x=1 := by
  apply base.one_of_mem_closedBall
  simp only [base,Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_inv,abs_of_pos hε]
  have H : ‖x-ξ‖≤ε := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
  rw [←div_eq_inv_mul]
  exact (div_le_one hε).mpr H

theorem cutoff_zero {ε : ℝ} (hε : 0<ε) (ξ : ℂ) {x : ℂ}
    (hx : 2*ε≤‖x-ξ‖) : cutoff ε ξ x=0 := by
  apply base.zero_of_le_dist
  simp only [base,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hε]
  rw [←div_eq_inv_mul]
  exact (le_div_iff₀ hε).mpr hx

theorem cutoff_support {ε : ℝ} (hε : 0<ε) (ξ : ℂ) :
    tsupport (cutoff ε ξ) ⊆ Metric.closedBall ξ (2*ε) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra H
  have hdist : 2*ε≤‖x-ξ‖ := by
    simp only [Metric.mem_closedBall,dist_eq_norm,not_le] at H
    exact H.le
  exact hx (cutoff_zero hε ξ hdist)

theorem cutoff_compact {ε : ℝ} (hε : 0<ε) (ξ : ℂ) :
    HasCompactSupport (cutoff ε ξ) :=
  (isCompact_closedBall ξ (2*ε)).of_isClosed_subset (isClosed_tsupport _) (cutoff_support hε ξ)

theorem cutoff_eventually_one {ε : ℝ} (hε : 0<ε) (ξ : ℂ) :
    cutoff ε ξ =ᶠ[𝓝 ξ] 1 := by
  filter_upwards [Metric.closedBall_mem_nhds ξ hε] with x hx
  exact cutoff_one hε ξ hx

/-- One actual finite bound for the fixed bump's derivatives through order two. -/
def derivativeBound : ℝ :=
  Classical.choose (base.hasCompactSupport.exists_bound_iteratedFDeriv
    (show ContDiff ℝ ∞ (fun x : ℂ => base x) from base.contDiff) 2)

theorem derivativeBound_nonneg : 0≤derivativeBound :=
  (Classical.choose_spec (base.hasCompactSupport.exists_bound_iteratedFDeriv
    (show ContDiff ℝ ∞ (fun x : ℂ => base x) from base.contDiff) 2)).1

theorem base_derivative_bound (i : ℕ) (hi : i≤2) (x : ℂ) :
    ‖iteratedFDeriv ℝ i (fun x : ℂ => base x) x‖≤derivativeBound :=
  (Classical.choose_spec (base.hasCompactSupport.exists_bound_iteratedFDeriv
    (show ContDiff ℝ ∞ (fun x : ℂ => base x) from base.contDiff) 2)).2 i hi x

/-- Genuine translation and scaling of every iterated derivative. -/
theorem derivative_scaled (i : ℕ) (ε : ℝ) (ξ x : ℂ) :
    iteratedFDeriv ℝ i (cutoff ε ξ) x=
      (ε⁻¹)^i • iteratedFDeriv ℝ i (fun z : ℂ => base z) (ε⁻¹ • (x-ξ)) := by
  have H := iteratedFDerivWithin_comp_sub (𝕜:=ℝ) (s:=Set.univ)
    (f:=fun z : ℂ => base (ε⁻¹ • z)) (x:=x) i ξ
  simp only [vadd_set_univ,iteratedFDerivWithin_univ] at H
  change iteratedFDeriv ℝ i (fun z : ℂ => base (ε⁻¹ • (z-ξ))) x=_
  rw [H,iteratedFDeriv_comp_const_smul ε⁻¹ (show ContDiff ℝ i (fun z : ℂ => base z) from base.contDiff)]

theorem derivative_norm_bound {ε : ℝ} (hε : 0<ε) (ξ x : ℂ) (i : ℕ) (hi : i≤2) :
    ‖iteratedFDeriv ℝ i (cutoff ε ξ) x‖≤derivativeBound/ε^i := by
  rw [derivative_scaled,norm_smul,Real.norm_eq_abs,abs_pow,abs_inv,abs_of_pos hε]
  calc
    _ ≤ (ε⁻¹)^i*derivativeBound :=
      mul_le_mul_of_nonneg_left (base_derivative_bound i hi _) (by positivity)
    _ = _ := by rw [inv_pow,div_eq_mul_inv];ring

theorem first_bound {ε : ℝ} (hε : 0<ε) (ξ x v : ℂ) :
    |fderiv ℝ (cutoff ε ξ) x v|≤derivativeBound/ε*‖v‖ := by
  have H : ‖fderiv ℝ (cutoff ε ξ) x‖≤derivativeBound/ε := by
    simpa only [norm_iteratedFDeriv_one,pow_one] using derivative_norm_bound hε ξ x 1 (by norm_num)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right H (norm_nonneg _))

theorem first_one_bound {ε : ℝ} (hε : 0<ε) (ξ x : ℂ) :
    |fderiv ℝ (cutoff ε ξ) x 1|≤derivativeBound/ε := by
  simpa only [norm_one,mul_one] using first_bound hε ξ x 1

theorem first_I_bound {ε : ℝ} (hε : 0<ε) (ξ x : ℂ) :
    |fderiv ℝ (cutoff ε ξ) x Complex.I|≤derivativeBound/ε := by
  simpa only [Complex.norm_I,mul_one] using first_bound hε ξ x Complex.I

theorem laplacian_bound {ε : ℝ} (hε : 0<ε) (ξ x : ℂ) :
    |Laplacian.laplacian (cutoff ε ξ) x|≤(2*derivativeBound)/ε^2 := by
  have H := derivative_norm_bound hε ξ x 2 (by norm_num)
  have H1 : |iteratedFDeriv ℝ 2 (cutoff ε ξ) x ![1,1]|≤derivativeBound/ε^2 := by
    have A := (iteratedFDeriv ℝ 2 (cutoff ε ξ) x).le_opNorm ![1,1]
    simpa using A.trans (mul_le_mul_of_nonneg_right H (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
  have HI : |iteratedFDeriv ℝ 2 (cutoff ε ξ) x ![Complex.I,Complex.I]|≤derivativeBound/ε^2 := by
    have A := (iteratedFDeriv ℝ 2 (cutoff ε ξ) x).le_opNorm ![Complex.I,Complex.I]
    simpa using A.trans (mul_le_mul_of_nonneg_right H (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  exact (abs_add_le _ _).trans ((add_le_add H1 HI).trans_eq (by ring))

theorem first_continuous (ε : ℝ) (ξ v : ℂ) :
    Continuous (fun x => fderiv ℝ (cutoff ε ξ) x v) :=
  ((cutoff_contDiff ε ξ).fderiv_right (m:=0) (by norm_num)).continuous.clm_apply continuous_const

theorem laplacian_continuous (ε : ℝ) (ξ : ℂ) :
    Continuous (Laplacian.laplacian (cutoff ε ξ)) :=
  PDELibNextR14.PhysicalWeakGeometry.laplacian_continuous (cutoff_contDiff ε ξ)

theorem first_support {ε : ℝ} (hε : 0<ε) (ξ v : ℂ) :
    tsupport (fun x => fderiv ℝ (cutoff ε ξ) x v) ⊆ Metric.closedBall ξ (2*ε) :=
  (tsupport_fderiv_apply_subset ℝ v).trans (cutoff_support hε ξ)

theorem laplacian_support {ε : ℝ} (hε : 0<ε) (ξ : ℂ) :
    tsupport (Laplacian.laplacian (cutoff ε ξ)) ⊆ Metric.closedBall ξ (2*ε) :=
  (PDELibNextR14.PhysicalWeakGeometry.laplacian_support).trans (cutoff_support hε ξ)

end PDELibNextR15.CenterCutoff
