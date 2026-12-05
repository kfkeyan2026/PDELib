import PDELibNextR12.Bubble.GeneralWeakMode

/-!
# A genuine separated ODE gives all compact cylinder weak tests

Original private PDELib R16 proof, OpenAI Codex. Reuses the actual slice-wise
integration-by-parts and Fubini proofs in GeneralWeakMode. The input is the
radial classical ODE, not a desired weak PDE or an abstract inverse. Preserve
inherited Mathlib/PDELib authorship and personal research-use scope.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR16.LowWeakMode
open PDELibNextR11 HighWeakRadial HighWeakSeries HighWeakTensor
open PDELibNextR12 GeneralWeakTest GeneralWeakMode
open PDELibBubble.Jacobi (p cz)

/-- Every actual C² separated profile satisfying its radial ODE satisfies the
cylinder weak equation for arbitrary, not necessarily separated, compact tests. -/
theorem mode_weak (b : Bool) (n : ℝ) {v g : ℝ → ℝ}
    (hv : ContDiff ℝ 2 v)
    (he : ∀t, deriv (deriv v) t+(2*p t-n^2)*v t=g t)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hs : HasCompactSupport Φ) :
    (∫z : ℝ × ℝ, (v z.1*angular b n z.2)*test Φ z ∂cylinderMeasure)=
      (∫z : ℝ × ℝ, g z.1*angular b n z.2*Φ z ∂cylinderMeasure) := by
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
    ((((((hv.deriv' : ContDiff ℝ 1 (deriv v)).continuous_deriv (by norm_num))).comp continuous_fst).mul (ca.comp continuous_snd)).mul hΦ.continuous).integrable_of_hasCompactSupport hs.mul_left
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
      have E := he z.1
      linear_combination (angular b n z.2*Φ z)*E

end PDELibNextR16.LowWeakMode
