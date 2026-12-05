import PDELibNextR12.Bubble.GeneralWeakTest
import PDELibNextR11.Bubble.HighWeakTensor

/-!
# Genuine two-variable tests for the high Green channels

Original private PDELib R12 proofs, 2026. Slice-wise integration by parts and
Fubini extend the real Green equation to arbitrary compact C² two-variable
tests, with no separation assumption and no differentiation of an infinite
series. Mathlib and inherited PDELib authors and source notices are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR12.GeneralWeakMode
open PDELibNextR11 HighWeakRadial HighWeakSeries HighWeakTensor
open PDELibNextR10.HighHalfLine
open PDELibNextR12.GeneralWeakTest
open PDELibBubble.Jacobi (p cz)

private theorem twice_continuous {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (deriv (deriv v)) := by
  have C : ContDiff ℝ 1 (deriv v) := hv.deriv'
  exact C.continuous_deriv (by norm_num)

/-- Transfer the actual radial second derivative of an arbitrary compact C²
plane test. Neither the test nor its support is required to be a product. -/
theorem radial_transfer {v a : ℝ → ℝ} {Φ : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (ha : Continuous a)
    (hΦ : ContDiff ℝ 2 Φ) (hs : HasCompactSupport Φ) :
    (∫z : ℝ × ℝ, v z.1*a z.2*second true Φ z ∂cylinderMeasure)=
      (∫z : ℝ × ℝ, deriv (deriv v) z.1*a z.2*Φ z ∂cylinderMeasure) := by
  have I : Integrable (fun z : ℝ × ℝ => v z.1*a z.2*second true Φ z) cylinderMeasure :=
    (((hv.continuous.comp continuous_fst).mul (ha.comp continuous_snd)).mul
      (second_continuous true hΦ)).integrable_of_hasCompactSupport (second_compact true hs).mul_left
  have J : Integrable (fun z : ℝ × ℝ => deriv (deriv v) z.1*a z.2*Φ z) cylinderMeasure :=
    ((((twice_continuous hv).comp continuous_fst).mul (ha.comp continuous_snd)).mul
      hΦ.continuous).integrable_of_hasCompactSupport hs.mul_left
  rw [integral_prod_symm _ I,integral_prod_symm _ J]
  apply integral_congr_ae
  filter_upwards [] with θ
  simp_rw [second_true hΦ]
  have E := integral_second_transfer hv (radial_contDiff hΦ θ) (radial_compact hs θ)
  calc
    _ = a θ*(∫t : ℝ, v t*deriv (deriv (fun s => Φ (s,θ))) t) := by
      rw [←integral_const_mul];congr 1;funext t;ring
    _ = a θ*(∫t : ℝ, deriv (deriv v) t*Φ (t,θ)) := by rw [E]
    _ = _ := by rw [←integral_const_mul];congr 1;funext t;ring

/-- Transfer the actual angular second derivative on arbitrary compact C²
plane tests, using the true trigonometric channel equation. -/
theorem angular_transfer (b : Bool) (n : ℝ) {v : ℝ → ℝ} {Φ : ℝ × ℝ → ℝ}
    (hv : Continuous v) (hΦ : ContDiff ℝ 2 Φ) (hs : HasCompactSupport Φ) :
    (∫z : ℝ × ℝ, v z.1*angular b n z.2*second false Φ z ∂cylinderMeasure)=
      (∫z : ℝ × ℝ, -n^2*v z.1*angular b n z.2*Φ z ∂cylinderMeasure) := by
  have ca := (HighWeakTensor.angular_contDiff b n).continuous
  have I : Integrable (fun z : ℝ × ℝ => v z.1*angular b n z.2*second false Φ z) cylinderMeasure :=
    (((hv.comp continuous_fst).mul (ca.comp continuous_snd)).mul
      (second_continuous false hΦ)).integrable_of_hasCompactSupport (second_compact false hs).mul_left
  have J : Integrable (fun z : ℝ × ℝ => -n^2*v z.1*angular b n z.2*Φ z) cylinderMeasure :=
    (((continuous_const.mul (hv.comp continuous_fst)).mul (ca.comp continuous_snd)).mul
      hΦ.continuous).integrable_of_hasCompactSupport hs.mul_left
  rw [integral_prod _ I,integral_prod _ J]
  apply integral_congr_ae
  filter_upwards [] with t
  simp_rw [second_false hΦ]
  have E := angular_weak b n (GeneralWeakTest.angular_contDiff hΦ t) (angular_compact hs t)
  calc
    _ = v t*(∫θ : ℝ, angular b n θ*deriv (deriv (fun s => Φ (t,s))) θ) := by
      rw [←integral_const_mul];congr 1;funext θ;ring
    _ = v t*(-n^2*(∫θ : ℝ, angular b n θ*Φ (t,θ))) := by rw [E]
    _ = _ := by rw [←mul_assoc,←integral_const_mul];congr 1;funext θ;ring

/-- The actual single high Green channel solves the cylinder weak equation for
all compact C² two-variable tests. -/
theorem mode_weak (b : Bool) {n : ℝ} (hn : 1<n) (T : ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hs : HasCompactSupport Φ) :
    (∫z : ℝ × ℝ, (inverse T n g z.1*angular b n z.2)*test Φ z ∂cylinderMeasure)=
      (∫z : ℝ × ℝ, g z.1*angular b n z.2*Φ z ∂cylinderMeasure) := by
  let v := inverse T n g
  have hv : ContDiff ℝ 2 v := inverse_contDiff hn T hg
  have ca := (HighWeakTensor.angular_contDiff b n).continuous
  have cv : Continuous (fun z : ℝ × ℝ => v z.1*angular b n z.2) :=
    (hv.continuous.comp continuous_fst).mul (ca.comp continuous_snd)
  have cp : Continuous p := by unfold p;exact continuous_const.sub (cz.pow 2)
  have Ir : Integrable (fun z : ℝ × ℝ => v z.1*angular b n z.2*second true Φ z) cylinderMeasure :=
    (cv.mul (second_continuous true hΦ)).integrable_of_hasCompactSupport (second_compact true hs).mul_left
  have Ip : Integrable (fun z : ℝ × ℝ => v z.1*angular b n z.2*(2*p z.1*Φ z)) cylinderMeasure :=
    (cv.mul ((continuous_const.mul (cp.comp continuous_fst)).mul hΦ.continuous)).integrable_of_hasCompactSupport hs.mul_left.mul_left
  have Ia : Integrable (fun z : ℝ × ℝ => v z.1*angular b n z.2*second false Φ z) cylinderMeasure :=
    (cv.mul (second_continuous false hΦ)).integrable_of_hasCompactSupport (second_compact false hs).mul_left
  have Jr : Integrable (fun z : ℝ × ℝ => deriv (deriv v) z.1*angular b n z.2*Φ z) cylinderMeasure :=
    ((((twice_continuous hv).comp continuous_fst).mul (ca.comp continuous_snd)).mul hΦ.continuous).integrable_of_hasCompactSupport hs.mul_left
  have Ja : Integrable (fun z : ℝ × ℝ => -n^2*v z.1*angular b n z.2*Φ z) cylinderMeasure :=
    (((continuous_const.mul (hv.continuous.comp continuous_fst)).mul (ca.comp continuous_snd)).mul hΦ.continuous).integrable_of_hasCompactSupport hs.mul_left
  calc
    _ = ∫z : ℝ × ℝ, v z.1*angular b n z.2*second true Φ z+
        v z.1*angular b n z.2*(2*p z.1*Φ z)+
        v z.1*angular b n z.2*second false Φ z ∂cylinderMeasure := by
      congr 1;funext z;unfold test;ring
    _ = (∫z : ℝ × ℝ, v z.1*angular b n z.2*second true Φ z ∂cylinderMeasure)+
        (∫z : ℝ × ℝ, v z.1*angular b n z.2*(2*p z.1*Φ z) ∂cylinderMeasure)+
        (∫z : ℝ × ℝ, v z.1*angular b n z.2*second false Φ z ∂cylinderMeasure) := by
      have H := integral_add (Ir.add Ip) Ia
      simp only [Pi.add_apply] at H
      rw [integral_add Ir Ip] at H
      exact H
    _ = (∫z : ℝ × ℝ, deriv (deriv v) z.1*angular b n z.2*Φ z ∂cylinderMeasure)+
        (∫z : ℝ × ℝ, v z.1*angular b n z.2*(2*p z.1*Φ z) ∂cylinderMeasure)+
        (∫z : ℝ × ℝ, -n^2*v z.1*angular b n z.2*Φ z ∂cylinderMeasure) := by
      rw [radial_transfer hv ca hΦ hs,angular_transfer b n hv.continuous hΦ hs]
    _ = ∫z : ℝ × ℝ, deriv (deriv v) z.1*angular b n z.2*Φ z+
        v z.1*angular b n z.2*(2*p z.1*Φ z)+
        -n^2*v z.1*angular b n z.2*Φ z ∂cylinderMeasure := by
      have H := integral_add (Jr.add Ip) Ja
      simp only [Pi.add_apply] at H
      rw [integral_add Jr Ip] at H
      exact H.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with z
      have E := right_inverse hn T z.1 hg
      change deriv (deriv v) z.1+(2*p z.1-n^2)*v z.1=g z.1 at E
      linear_combination (angular b n z.2*Φ z)*E

end PDELibNextR12.GeneralWeakMode
