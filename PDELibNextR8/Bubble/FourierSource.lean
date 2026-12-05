import PDELibNextR7.Bubble.PhysicalSourceNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Actual angular Fourier sources in the physical bubble norm

Original private PDELib proofs, 2026. The R7 physical weight is transported around
an entire physical circle and integrated, rather than sampled along one ray.
The cosine/sine normalization is `1/π`, so the resulting channel estimate has a
factor 2. No Fourier reconstruction or general-domain inverse is asserted.
Mathlib supplies the complex exponential, Bochner integral and continuity APIs.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR8.FourierSource
open PDELibNextR7 MovingProjection PhysicalSourceNorm

def circlePoint (δ : ℝ) (ξ : ℂ) (t θ : ℝ) : ℂ :=
  ξ+(δ:ℂ)*((Real.exp t:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))

/-- First harmonics are obtained by k=cos or k=sin. -/
def angularSource (δ : ℝ) (ξ : ℂ) (F : ℂ → ℝ) (k : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1/Real.pi)*∫ θ in (0:ℝ)..2*Real.pi,
    (δ*Real.exp t)^2*F (circlePoint δ ξ t θ)*k θ

def cosineSource (δ : ℝ) (ξ : ℂ) (F : ℂ → ℝ) := angularSource δ ξ F Real.cos
def sineSource (δ : ℝ) (ξ : ℂ) (F : ℂ → ℝ) := angularSource δ ξ F Real.sin

theorem circle_distance {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (t θ : ℝ) :
    ‖circlePoint δ ξ t θ-ξ‖=δ*Real.exp t := by
  simp [circlePoint,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hδ]

theorem weight_on_circle {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (t θ : ℝ) :
    sourceWeight (δ^2) ξ (circlePoint δ ξ t θ)=
      δ^2*(Real.sqrt (1+Real.exp (2*t)))^3 := by
  have W := sourceWeight_rescaled hδ ξ ((Real.exp t:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))
  simpa only [circlePoint,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos t),
    show (Real.exp t)^2=Real.exp (2*t) by rw [show 2*t=t+t by ring,Real.exp_add,pow_two]] using W

/-- The same weighted physical bound holds at every angle, including moving centres. -/
theorem angular_integrand_bound {δ M t θ : ℝ} (hδ : 0<δ) (ξ : ℂ) (F : ℂ → ℝ)
    (hF : sourceWeight (δ^2) ξ (circlePoint δ ξ t θ)*|F (circlePoint δ ξ t θ)|≤M) :
    |(δ*Real.exp t)^2*F (circlePoint δ ξ t θ)|≤M*profile t := by
  rw [weight_on_circle hδ ξ t θ] at hF
  unfold profile
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),←mul_div_assoc]
  apply (le_div_iff₀ (show 0<(Real.sqrt (1+Real.exp (2*t)))^3 by positivity)).mpr
  have H := mul_le_mul_of_nonneg_left hF (Real.exp_pos (2*t)).le
  have E : Real.exp (2*t)=(Real.exp t)^2 := by
    rw [show 2*t=t+t by ring,Real.exp_add,pow_two]
  rw [E] at H ⊢
  nlinarith

/-- Actual normalized angular integration, with the declared Fourier normalization. -/
theorem angularSource_bound {δ M t : ℝ} (hδ : 0<δ) (hM : 0≤M)
    (ξ : ℂ) (F : ℂ → ℝ) (k : ℝ → ℝ)
    (hk : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi), |k θ|≤1)
    (hF : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi),
      sourceWeight (δ^2) ξ (circlePoint δ ξ t θ)*|F (circlePoint δ ξ t θ)|≤M) :
    |angularSource δ ξ F k t|≤(2*M)*profile t := by
  have hp : 0<2*Real.pi := by positivity
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=2*Real.pi) (C:=M*profile t)
    (f:=fun θ => (δ*Real.exp t)^2*F (circlePoint δ ξ t θ)*k θ) (fun θ hθ => by
      have hi' : θ ∈ Ioc (0:ℝ) (2*Real.pi) := by
        simpa only [uIoc_of_le hp.le] using hθ
      have hi : θ ∈ Icc (0:ℝ) (2*Real.pi) := ⟨hi'.1.le,hi'.2⟩
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (angular_integrand_bound hδ ξ F (hF θ hi)) (hk θ hi)
        (abs_nonneg _) (mul_nonneg hM (profile_nonneg t))).trans_eq (mul_one _))
  simp only [Real.norm_eq_abs,sub_zero,abs_of_pos hp] at H
  unfold angularSource
  rw [abs_mul,abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  have H' := mul_le_mul_of_nonneg_left H (one_div_nonneg.mpr Real.pi_pos.le)
  apply H'.trans_eq
  field_simp

theorem cosineSource_bound {δ M t : ℝ} (hδ : 0<δ) (hM : 0≤M)
    (ξ : ℂ) (F : ℂ → ℝ)
    (hF : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi),
      sourceWeight (δ^2) ξ (circlePoint δ ξ t θ)*|F (circlePoint δ ξ t θ)|≤M) :
    |cosineSource δ ξ F t|≤(2*M)*profile t :=
  angularSource_bound hδ hM ξ F Real.cos (fun θ _ => Real.abs_cos_le_one θ) hF

theorem sineSource_bound {δ M t : ℝ} (hδ : 0<δ) (hM : 0≤M)
    (ξ : ℂ) (F : ℂ → ℝ)
    (hF : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi),
      sourceWeight (δ^2) ξ (circlePoint δ ξ t θ)*|F (circlePoint δ ξ t θ)|≤M) :
    |sineSource δ ξ F t|≤(2*M)*profile t :=
  angularSource_bound hδ hM ξ F Real.sin (fun θ _ => Real.abs_sin_le_one θ) hF

theorem angularSource_continuous (δ : ℝ) (ξ : ℂ) {F : ℂ → ℝ} (hF : Continuous F)
    {k : ℝ → ℝ} (hk : Continuous k) : Continuous (angularSource δ ξ F k) := by
  have h : Continuous (fun p : ℝ × ℝ =>
      (δ*Real.exp p.1)^2*F (circlePoint δ ξ p.1 p.2)*k p.2) := by
    unfold circlePoint
    fun_prop
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 (2*Real.pi))

/-- A genuine Fourier coefficient now enters the previously verified channel norm. -/
theorem angular_size_bound {δ L T M : ℝ} (hδ : 0<δ) (hLT : L≤T) (hM : 0≤M)
    (ξ : ℂ) {F : ℂ → ℝ} (hc : Continuous F) {k : ℝ → ℝ} (hk : Continuous k)
    (hk1 : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi), |k θ|≤1)
    (hF : ∀ t ∈ Icc L T, ∀ θ ∈ Icc (0:ℝ) (2*Real.pi),
      sourceWeight (δ^2) ξ (circlePoint δ ξ t θ)*|F (circlePoint δ ξ t θ)|≤M) :
    TranslationGreen.size L T (angularSource δ ξ F k)≤4*(1+max T 0)*M := by
  have H := size_bound hLT (show 0≤2*M by positivity)
    (angularSource_continuous δ ξ hc hk)
    (fun t ht => angularSource_bound hδ hM ξ F k hk1 (hF t ht))
  exact H.trans_eq (by ring)

end PDELibNextR8.FourierSource
