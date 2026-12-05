import PDELibNextR12.Bubble.GeneralWeakTest
import PDELibNextR7.Bubble.ProjectionResidual
import PDELibNextR8.Bubble.FourierSource

/-!
# Actual logarithmic polar pullback of the Cartesian Laplacian

Original private PDELib R13 proofs, 2026. This module differentiates arbitrary
C² physical test functions along the actual translated logarithmic polar map.
The second-order chain rule and cancellation are proved from real Fréchet
calculus. No weak-PDE, coordinate transformation formula or inverse is assumed.
All inherited Mathlib and PDELib authors and private-source notices are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace
open scoped ContDiff
namespace PDELibNextR13.PolarDifferential
open PDELibNextR12.GeneralWeakTest

/-- A real C² chain rule along a curve, with actual first/second curve derivatives. -/
theorem second_curve {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    {γ v : ℝ → ℂ} (hγ : ∀s, HasDerivAt γ (v s) s)
    {a : ℂ} {t : ℝ} (hv : HasDerivAt v a t) :
    deriv (deriv (fun s => f (γ s))) t =
      fderiv ℝ (fderiv ℝ f) (γ t) (v t) (v t)+fderiv ℝ f (γ t) a := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have E : deriv (fun s => f (γ s))=fun s => fderiv ℝ f (γ s) (v s) := by
    funext s
    exact ((hfd (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)).deriv
  rw [E]
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)
  exact (((hd (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)).clm_apply hv).deriv

def ray (δ t θ : ℝ) : ℂ :=
  (δ*Real.exp t*Real.cos θ) • (1:ℂ)+(δ*Real.exp t*Real.sin θ) • Complex.I

def tangent (δ t θ : ℝ) : ℂ :=
  (-(δ*Real.exp t*Real.sin θ)) • (1:ℂ)+(δ*Real.exp t*Real.cos θ) • Complex.I

def point (δ : ℝ) (ξ : ℂ) (t θ : ℝ) : ℂ := ξ+ray δ t θ

def pullback (δ : ℝ) (ξ : ℂ) (f : ℂ → ℝ) (z : ℝ × ℝ) : ℝ :=
  f (point δ ξ z.1 z.2)

theorem radial_ray (δ θ t : ℝ) : HasDerivAt (fun s => ray δ s θ) (ray δ t θ) t := by
  exact ((((Real.hasDerivAt_exp t).const_mul δ).mul_const (Real.cos θ)).smul_const (1:ℂ)).add
    ((((Real.hasDerivAt_exp t).const_mul δ).mul_const (Real.sin θ)).smul_const Complex.I)

theorem angular_ray (δ t θ : ℝ) : HasDerivAt (ray δ t) (tangent δ t θ) θ := by
  convert (((Real.hasDerivAt_cos θ).const_mul (δ*Real.exp t)).smul_const (1:ℂ)).add
    (((Real.hasDerivAt_sin θ).const_mul (δ*Real.exp t)).smul_const Complex.I) using 1
  · rfl
  · simp only [tangent,mul_neg]

theorem angular_tangent (δ t θ : ℝ) :
    HasDerivAt (tangent δ t) (-ray δ t θ) θ := by
  convert ((((Real.hasDerivAt_sin θ).const_mul (δ*Real.exp t)).neg).smul_const (1:ℂ)).add
    (((Real.hasDerivAt_cos θ).const_mul (δ*Real.exp t)).smul_const Complex.I) using 1
  · funext s
    simp only [tangent, Pi.add_apply]
    rfl
  · simp only [ray, neg_add, neg_smul, mul_neg]

theorem radial_point (δ : ℝ) (ξ : ℂ) (θ t : ℝ) :
    HasDerivAt (fun s => point δ ξ s θ) (ray δ t θ) t :=
  (radial_ray δ θ t).const_add ξ

theorem angular_point (δ : ℝ) (ξ : ℂ) (t θ : ℝ) :
    HasDerivAt (point δ ξ t) (tangent δ t θ) θ :=
  (angular_ray δ t θ).const_add ξ

theorem point_contDiff (δ : ℝ) (ξ : ℂ) {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : ℝ × ℝ => point δ ξ z.1 z.2) := by
  unfold point ray
  exact contDiff_const.add
    (((contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst)).mul
      (Real.contDiff_cos.comp contDiff_snd)).smul contDiff_const |>.add
      (((contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst)).mul
        (Real.contDiff_sin.comp contDiff_snd)).smul contDiff_const))

theorem pullback_contDiff (δ : ℝ) (ξ : ℂ) {f : ℂ → ℝ} {n : ℕ∞ω}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (pullback δ ξ f) :=
  hf.comp (point_contDiff δ ξ)

theorem point_eq_circlePoint (δ : ℝ) (ξ : ℂ) (t θ : ℝ) :
    point δ ξ t θ=PDELibNextR8.FourierSource.circlePoint δ ξ t θ := by
  unfold point ray PDELibNextR8.FourierSource.circlePoint
  rw [Complex.exp_ofReal_mul_I]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

/-- Rotation invariance of the trace, requiring only genuine real bilinearity. -/
theorem trace_rotation (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (x y : ℝ) :
    B (x • (1:ℂ)+y • Complex.I) (x • (1:ℂ)+y • Complex.I)+
    B ((-y) • (1:ℂ)+x • Complex.I) ((-y) • (1:ℂ)+x • Complex.I)=
    (x^2+y^2)*(B 1 1+B Complex.I Complex.I) := by
  simp only [map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  ring

theorem ray_trace (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (δ t θ : ℝ) :
    B (ray δ t θ) (ray δ t θ)+B (tangent δ t θ) (tangent δ t θ)=
    (δ*Real.exp t)^2*(B 1 1+B Complex.I Complex.I) := by
  rw [ray, tangent, trace_rotation]
  have E : (δ*Real.exp t*Real.cos θ)^2+(δ*Real.exp t*Real.sin θ)^2=
      (δ*Real.exp t)^2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [E]

theorem radial_second (δ : ℝ) (ξ : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (t θ : ℝ) : second true (pullback δ ξ f) (t,θ)=
      fderiv ℝ (fderiv ℝ f) (point δ ξ t θ) (ray δ t θ) (ray δ t θ)+
      fderiv ℝ f (point δ ξ t θ) (ray δ t θ) := by
  rw [second_true (pullback_contDiff δ ξ hf)]
  exact second_curve hf (radial_point δ ξ θ) (radial_ray δ θ t)

theorem angular_second (δ : ℝ) (ξ : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (t θ : ℝ) : second false (pullback δ ξ f) (t,θ)=
      fderiv ℝ (fderiv ℝ f) (point δ ξ t θ) (tangent δ t θ) (tangent δ t θ)-
      fderiv ℝ f (point δ ξ t θ) (ray δ t θ) := by
  rw [second_false (pullback_contDiff δ ξ hf)]
  simpa only [pullback,map_neg,sub_eq_add_neg] using
    second_curve hf (angular_point δ ξ t) (angular_tangent δ t θ)

/-- Exact Cartesian Laplacian of any C² physical test after logarithmic polar
pullback. This is a proved chain rule, not a supplied coordinate PDE. -/
theorem laplacian_pullback (δ : ℝ) (ξ : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (t θ : ℝ) :
    second true (pullback δ ξ f) (t,θ)+second false (pullback δ ξ f) (t,θ)=
      (δ*Real.exp t)^2*Laplacian.laplacian f (point δ ξ t θ) := by
  rw [radial_second δ ξ hf, angular_second δ ξ hf]
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have H := ray_trace (fderiv ℝ (fderiv ℝ f) (point δ ξ t θ)) δ t θ
  linarith

/-- The actual R12 adjoint cylinder test becomes the physical Laplacian plus
its actual radial potential. -/
theorem adjoint_pullback (δ : ℝ) (ξ : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (t θ : ℝ) : test (pullback δ ξ f) (t,θ)=
      (δ*Real.exp t)^2*Laplacian.laplacian f (point δ ξ t θ)+
        2*PDELibBubble.Jacobi.p t*f (point δ ξ t θ) := by
  have H := laplacian_pullback δ ξ hf t θ
  unfold test pullback at *
  linarith

/-- The logarithmic-cylinder coefficient is exactly the density of the actual
normalized Gelfand bubble, with the area factor included. -/
theorem density_pullback {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (t θ : ℝ) :
    (δ*Real.exp t)^2 * Real.exp (PDELibNextR7.MovingProjection.wholeBubble
      (δ^2) ξ (point δ ξ t θ))=2*PDELibBubble.Jacobi.p t := by
  rw [PDELibNextR7.MovingProjection.wholeBubble_density (sq_pos_of_pos hδ)]
  unfold PDELibNextR7.MovingProjection.sqDist
  rw [point_eq_circlePoint, PDELibNextR8.FourierSource.circle_distance hδ]
  have E : Real.exp (2*t)=(Real.exp t)^2 := by
    rw [show 2*t=t+t by ring, Real.exp_add, pow_two]
  unfold PDELibBubble.Jacobi.p PDELibBubble.Jacobi.z
  rw [E]
  have A : δ^2+(δ*Real.exp t)^2≠0 := by positivity
  have B : (Real.exp t)^2+1≠0 := by positivity
  field_simp
  ring

/-- The actual cylinder adjoint equals the full physical bubble-linearized
operator on every C² test, with the proved positive area factor. -/
theorem physical_adjoint_pullback {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (t θ : ℝ) :
    test (pullback δ ξ f) (t,θ)= (δ*Real.exp t)^2*
      (Laplacian.laplacian f (point δ ξ t θ)+
        Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ
          (point δ ξ t θ))*f (point δ ξ t θ)) := by
  rw [adjoint_pullback δ ξ hf, mul_add, ←mul_assoc, density_pullback hδ]

theorem area_factor_pos {δ : ℝ} (hδ : 0<δ) (t : ℝ) :
    0<(δ*Real.exp t)^2 := sq_pos_of_pos (mul_pos hδ (Real.exp_pos t))

end PDELibNextR13.PolarDifferential
