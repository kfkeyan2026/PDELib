import PDELibNextR14.Bubble.PeriodicWeak
import PDELibNextR12.Bubble.PeriodicModes

/-!
# Actual full-period orthogonality of high and low angular modes

Original private PDELib R16 proofs, OpenAI Codex. Orthogonality follows by
actual twice integration by parts with the inherited compact angular partition;
both error integrals cancel. This is not an assumed Fourier orthogonality law.
All inherited author/source and private research-use notices are preserved.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR16.ChannelMomentsAngular
open PDELibNextR11 HighWeakTensor
open PDELibNextR13.AngularPhysical
open PDELibNextR14 PeriodicCutoff PeriodicWeak
open PDELibNextR12.PeriodicModes

/-- Distinct squared periodic angular frequencies have zero real pairing. -/
theorem orthogonal (b c : Bool) (n m : ℝ)
    (pn : Function.Periodic (angular b n) (2*Real.pi))
    (pm : Function.Periodic (angular c m) (2*Real.pi)) (hnm : n^2≠m^2) :
    (∫θ in Ioo (-Real.pi) Real.pi, angular b n θ*angular c m θ)=0 := by
  let ψ := angular c m
  have hψ : ContDiff ℝ 2 ψ := angular_contDiff c m
  have hψ1 : Continuous (deriv ψ) := hψ.continuous_deriv (by norm_num)
  have hψ2 : Continuous (deriv (deriv ψ)) :=
    (hψ.deriv' : ContDiff ℝ 1 (deriv ψ)).continuous_deriv (by norm_num)
  have H := angular_weak b n (cutoff_contDiff.mul hψ) cutoff_compact.mul_right
  have L : (∫θ : ℝ,angular b n θ*deriv (deriv (fun s => cutoff s*ψ s)) θ)=
      ∫θ in Ioo (-Real.pi) Real.pi,angular b n θ*deriv (deriv ψ) θ := by
    have E (θ : ℝ) : deriv (deriv (fun s => cutoff s*ψ s)) θ=
        cutoff θ*deriv (deriv ψ) θ+2*deriv cutoff θ*deriv ψ θ+
          deriv (deriv cutoff) θ*ψ θ := by
      rw [second_product cutoff_contDiff hψ]
      ring
    simp_rw [E]
    exact angular_fold (angular_contDiff b n).continuous hψ2 hψ1 hψ.continuous
      pn (deriv_periodic (deriv_periodic pm)) (deriv_periodic pm) pm
  have R : (∫θ : ℝ,angular b n θ*(cutoff θ*ψ θ))=
      ∫θ in Ioo (-Real.pi) Real.pi,angular b n θ*ψ θ := by
    have HH := PDELibNextR14.PeriodicCancellation.cutoff_integral
      ((angular_contDiff b n).continuous.mul hψ.continuous) (pn.mul pm)
    convert HH using 1
    apply integral_congr_ae
    filter_upwards [] with θ
    simp only [Pi.mul_apply]
    ring
  change (∫θ : ℝ,angular b n θ*deriv (deriv (fun s => cutoff s*ψ s)) θ)=
    -n^2*(∫θ : ℝ,angular b n θ*(cutoff θ*ψ θ)) at H
  rw [L,R] at H
  have A : (∫θ in Ioo (-Real.pi) Real.pi,angular b n θ*deriv (deriv ψ) θ)=
      -m^2*(∫θ in Ioo (-Real.pi) Real.pi,angular b n θ*ψ θ) := by
    have E (θ : ℝ) : angular b n θ*deriv (deriv ψ) θ=
        -m^2*(angular b n θ*ψ θ) := by
      rw [angular_second c m θ]
      dsimp [ψ]
      ring
    simp_rw [E]
    exact integral_const_mul _ _
  rw [A] at H
  have Z : (n^2-m^2)*(∫θ in Ioo (-Real.pi) Real.pi,angular b n θ*ψ θ)=0 := by linarith
  exact (mul_eq_zero.mp Z).resolve_left (sub_ne_zero.mpr hnm)

theorem constant_periodic : Function.Periodic (angular true 0) (2*Real.pi) := by
  intro θ
  simp [angular]

theorem first_periodic (c : Bool) : Function.Periodic (angular c 1) (2*Real.pi) := by
  intro θ
  cases c <;> simp [angular,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem high_mean_zero (b : Bool) (k : ℕ) :
    (∫θ in Ioo (-Real.pi) Real.pi,angularFamily b k θ)=0 := by
  have H := orthogonal b true ((k:ℝ)+2) 0 (angularFamily_periodic b k) constant_periodic
    (by have := Nat.cast_nonneg (α:=ℝ) k;nlinarith)
  simpa only [angular,ite_true,zero_mul,Real.cos_zero,mul_one,angularFamily] using H

theorem high_first_zero (b c : Bool) (k : ℕ) :
    (∫θ in Ioo (-Real.pi) Real.pi,angularFamily b k θ*angular c 1 θ)=0 :=
  orthogonal b c ((k:ℝ)+2) 1 (angularFamily_periodic b k) (first_periodic c)
    (by have := Nat.cast_nonneg (α:=ℝ) k;nlinarith)

end PDELibNextR16.ChannelMomentsAngular
