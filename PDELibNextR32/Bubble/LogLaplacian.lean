import PDELibNextR31.Bubble.LogCutoff
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Actual Laplacian and derivative bounds of the logarithmic cutoff

Original private PDELib R32 proofs by OpenAI Codex (contributor log_laplacian_r32).
The actual smooth transition, its derivatives, and real Frechet calculus are
reused from Mathlib contributors; the cutoff itself is the accepted R31 field.
Constants are obtained from genuine compactly supported profile derivatives.
Preserve inherited PDELib, Mathlib and DifferentialGeometry authors/licenses.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric Filter InnerProductSpace
open scoped Topology RealInnerProductSpace
namespace PDELibNextR32.LogLaplacian
open PDELibNextR31.LogCutoff

set_option maxHeartbeats 2000000

/-- The actual transition derivative is supported on the fixed unit interval. -/
theorem profile_first_support : tsupport (deriv Real.smoothTransition) ⊆ Icc (0:ℝ) 1 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra h
  simp only [mem_Icc, not_and_or, not_le] at h
  rcases h with h | h
  · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    exact hx (by rw [he.deriv_eq]; simp)
  · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    exact hx (by rw [he.deriv_eq]; simp)

theorem profile_first_compact : HasCompactSupport (deriv Real.smoothTransition) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure profile_first_support

theorem profile_first_smooth : ContDiff ℝ 1 (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff : ContDiff ℝ 2 Real.smoothTransition).deriv'

def firstBound : ℝ := Classical.choose
  (profile_first_smooth.continuous.bounded_above_of_compact_support profile_first_compact)

theorem profile_first_bound (t : ℝ) : |deriv Real.smoothTransition t| ≤ firstBound :=
  Classical.choose_spec
    (profile_first_smooth.continuous.bounded_above_of_compact_support profile_first_compact) t

theorem firstBound_nonneg : 0 ≤ firstBound :=
  (abs_nonneg _).trans (profile_first_bound 0)

def secondBound : ℝ := Classical.choose
  ((profile_first_smooth.continuous_deriv (by norm_num)).bounded_above_of_compact_support
    profile_first_compact.deriv)

theorem profile_second_bound (t : ℝ) : |deriv (deriv Real.smoothTransition) t| ≤ secondBound :=
  Classical.choose_spec
    ((profile_first_smooth.continuous_deriv (by norm_num)).bounded_above_of_compact_support
      profile_first_compact.deriv) t

theorem secondBound_nonneg : 0 ≤ secondBound :=
  (abs_nonneg _).trans (profile_second_bound 0)

/-- Exact actual first derivative, in the Hilbert tangent space. -/
theorem cutoff_fderiv_eq {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ z : ℂ)
    (hz : z≠ξ) : fderiv ℝ (cutoff a T ξ) z =
      (-(deriv Real.smoothTransition (argument a T ξ z))/(T*‖z-ξ‖^2)) •
        innerSL ℝ (z-ξ) := by
  ext v
  simpa only [smul_apply,innerSL_apply_apply,smul_eq_mul] using
    cutoff_fderiv_apply ha hT ξ z v hz

/-- The uniform bound is on the genuine derivative, not supplied data. -/
theorem cutoff_fderiv_norm_bound {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ z : ℂ)
    (hz : z≠ξ) : ‖fderiv ℝ (cutoff a T ξ) z‖ ≤ firstBound/(T*‖z-ξ‖) := by
  have hr : 0<‖z-ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  rw [cutoff_fderiv_eq ha hT ξ z hz,norm_smul,Real.norm_eq_abs,
    abs_div,abs_neg,abs_of_pos (mul_pos hT (sq_pos_of_pos hr)),innerSL_apply_norm]
  calc
    _ ≤ firstBound/(T*‖z-ξ‖^2)*‖z-ξ‖ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (profile_first_bound _) (by positivity)) hr.le
    _ = _ := by field_simp

private theorem sq_norm_cartesian (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply,pow_two]

private def gradient (a T : ℝ) (ξ z : ℂ) : ℂ →L[ℝ] ℝ :=
  (-(deriv Real.smoothTransition (argument a T ξ z))/(T*‖z-ξ‖^2)*(z-ξ).re) • Complex.reCLM +
  (-(deriv Real.smoothTransition (argument a T ξ z))/(T*‖z-ξ‖^2)*(z-ξ).im) • Complex.imCLM

private theorem cutoff_gradient_eq {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ z : ℂ)
    (hz : z≠ξ) : fderiv ℝ (cutoff a T ξ) z=gradient a T ξ z := by
  ext v
  rw [cutoff_fderiv_apply ha hT ξ z v hz]
  simp [gradient,real_inner_eq_re_inner,RCLike.inner_apply]
  ring

/-- In dimension two the first-profile-derivative radial terms cancel exactly. -/
theorem cutoff_laplacian_eq {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ z : ℂ)
    (hz : z≠ξ) : Laplacian.laplacian (cutoff a T ξ) z=
      deriv (deriv Real.smoothTransition) (argument a T ξ z)/(T^2*‖z-ξ‖^2) := by
  have hr := (Complex.reCLM.hasFDerivAt (x:=z)).sub_const ξ.re
  have hi := (Complex.imCLM.hasFDerivAt (x:=z)).sub_const ξ.im
  have hq := (hr.pow 2).add (hi.pow 2)
  have hn : (z.re-ξ.re)^2+(z.im-ξ.im)^2≠0 := by
    rw [←Complex.sub_re,←Complex.sub_im,←sq_norm_cartesian]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
  have hInv := (hasDerivAt_inv (mul_ne_zero hT.ne' hn)).comp_hasFDerivAt z (hq.const_mul T)
  have hP := ((profile_first_smooth.differentiable (by norm_num) _).hasDerivAt).comp_hasFDerivAt z
    (argument_hasFDerivAt ha hT ξ z hz)
  have hC := hP.neg.mul hInv
  have H := ((hC.mul hr).smul_const Complex.reCLM).add ((hC.mul hi).smul_const Complex.imCLM)
  simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,
    Complex.reCLM_apply,Complex.imCLM_apply,←Complex.sub_re,←Complex.sub_im,
    ←sq_norm_cartesian,←div_eq_mul_inv] at H
  change HasFDerivAt (𝕜:=ℝ) (gradient a T ξ) _ z at H
  have he : fderiv ℝ (cutoff a T ξ) =ᶠ[𝓝 z] gradient a T ξ := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact cutoff_gradient_eq ha hT ξ w hw
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [he.fderiv_eq,H.fderiv]
  simp [real_inner_eq_re_inner,RCLike.inner_apply,sq_norm_cartesian]
  field_simp
  ring

/-- A true uniform Laplacian bound from the fixed transition's second derivative. -/
theorem cutoff_laplacian_bound {a T : ℝ} (ha : 0<a) (hT : 0<T) (ξ z : ℂ)
    (hz : z≠ξ) : |Laplacian.laplacian (cutoff a T ξ) z|≤secondBound/(T^2*‖z-ξ‖^2) := by
  rw [cutoff_laplacian_eq ha hT ξ z hz,abs_div,abs_of_nonneg (by positivity : 0≤T^2*‖z-ξ‖^2)]
  exact div_le_div_of_nonneg_right (profile_second_bound _) (by positivity)

end PDELibNextR32.LogLaplacian
