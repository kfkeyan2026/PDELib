module
public import PDELibNextR3.Elliptic.BallInversion
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Boundary decay for the Kelvin Green kernel in a Euclidean ball
The exact formula exhibits its first-order factor in distance to the
boundary, for every noncentral pole and every negative Newton exponent.
Private research; original PDELib proof using Mathlib's mean value theorem. -/
@[expose] public noncomputable section
open Set
namespace PDELib.Elliptic.BallInversion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem boundary_factor {a x : E} (ha : a ≠ 0) (hb : ‖a‖ < 1) (hx : ‖x‖ < 1)
    (hne : x ≠ a) (p : ℝ) :
    ∃ t ∈ Ioo ‖x-a‖ (imageDistance a x),
      ‖x-a‖^p - imageDistance a x ^ p =
        (-p * t^(p-1)) * (1-‖a‖^2) * (1+‖x‖) * (1-‖x‖) / (imageDistance a x + ‖x-a‖) := by
  let D := ‖x-a‖
  let K := imageDistance a x
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hDK : D < K := inside ha hb hx
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ => r^p) (fun r => p*r^(p-1)) hDK
    (fun r hr => (Real.continuousAt_rpow_const r p (Or.inl (hD.trans_le hr.1).ne')).continuousWithinAt)
    (fun r hr => Real.hasDerivAt_rpow_const (Or.inl (hD.trans hr.1).ne'))
  have hmul : (p*t^(p-1))*(K-D) = K^p-D^p := (eq_div_iff (sub_ne_zero.mpr hDK.ne')).mp h
  have hgap : (K-D)*(K+D) = (1-‖a‖^2)*(1-‖x‖^2) := by
    rw [show (K-D)*(K+D) = K^2-D^2 by ring]
    exact square_gap ha x
  refine ⟨t,ht,?_⟩
  change D^p-K^p = _ / (K+D)
  apply (eq_div_iff (add_pos (hD.trans hDK) hD).ne').mpr
  calc
    (D^p-K^p)*(K+D) = -((p*t^(p-1))*(K-D))*(K+D) := by rw [hmul]; ring
    _ = (-p*t^(p-1))*((K-D)*(K+D)) := by ring
    _ = _ := by rw [hgap]; ring

end PDELib.Elliptic.BallInversion
