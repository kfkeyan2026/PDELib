module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # Kelvin inversion for the Dirichlet Green function of a ball
The reflected and physical pole distances differ by the product of their
two boundary defining functions. All identities are in the original real
inner-product space. Private research; original PDELib proofs using Mathlib. -/
@[expose] public noncomputable section
open InnerProductSpace
open scoped RealInnerProductSpace
namespace PDELib.Elliptic.BallInversion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def image (a : E) : E := (‖a‖ ^ 2)⁻¹ • a

def imageDistance (a x : E) : ℝ := ‖a‖ * ‖x - image a‖

theorem norm_image {a : E} (ha : a ≠ 0) : ‖image a‖ = ‖a‖⁻¹ := by
  have h := norm_ne_zero_iff.mpr ha
  rw [image,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  field_simp

theorem square_gap {a : E} (ha : a ≠ 0) (x : E) :
    imageDistance a x ^ 2 - ‖x-a‖^2 = (1-‖a‖^2)*(1-‖x‖^2) := by
  have h := norm_ne_zero_iff.mpr ha
  rw [imageDistance,mul_pow,norm_sub_sq_real,norm_sub_sq_real,norm_image ha]
  simp only [image,real_inner_smul_right]
  field_simp
  ring

theorem on_sphere {a x : E} (ha : a ≠ 0) (hx : ‖x‖ = 1) :
    imageDistance a x = ‖x-a‖ := by
  have h := square_gap ha x
  rw [hx] at h
  have hn : 0 ≤ imageDistance a x := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (x-a)]

theorem inside {a x : E} (ha : a ≠ 0) (h₁ : ‖a‖ < 1) (h₂ : ‖x‖ < 1) :
    ‖x-a‖ < imageDistance a x := by
  have h := square_gap ha x
  have hp : 0 < (1-‖a‖^2)*(1-‖x‖^2) := by
    apply mul_pos <;> nlinarith [norm_nonneg a,norm_nonneg x]
  have hn : 0 ≤ imageDistance a x := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (x-a)]

/-- The raw Newton difference is positive at every interior point off its
pole and vanishes on the unit sphere. The exponent can be any negative real. -/
theorem kernel_sign {a : E} (ha : a ≠ 0) (h₁ : ‖a‖ < 1) {p : ℝ} (hp : p < 0) :
    (∀ x : E, ‖x‖ < 1 → x ≠ a → 0 < ‖x-a‖ ^ p - imageDistance a x ^ p) ∧
      ∀ x : E, ‖x‖ = 1 → ‖x-a‖ ^ p - imageDistance a x ^ p = 0 := by
  constructor
  · intro x hx hxa
    exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg (norm_pos_iff.mpr (sub_ne_zero.mpr hxa))
      (inside ha h₁ hx) hp)
  · intro x hx
    rw [on_sphere ha hx,sub_self]

end PDELib.Elliptic.BallInversion
