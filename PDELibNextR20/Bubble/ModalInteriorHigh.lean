import PDELibNextR20.Bubble.ModalInterior

/-!
# High-mode source uniqueness without endpoint derivatives

Original private PDELib R20 proofs by OpenAI Codex, 2026. Reuses the actual
R10 improper Green inverse and accepted R19 estimates, preserving all inherited
PDELib and Mathlib authorship. Derivatives are required only at t<T; continuity
on the closed half-line provides the trace. Private research use only; no
external publication or transmission.
-/
noncomputable section
open Real Set
namespace PDELibNextR20.ModalInteriorHigh
open PDELibBubble.Jacobi (p)

/-- Same actual source and outer trace uniquely determine a bounded profile. -/
theorem same_source {n T Mu Mv : ℝ} (hn : 1<n)
    {u du v dv g : ℝ → ℝ}
    (cu : ContinuousOn u (Iic T)) (cv : ContinuousOn v (Iic T))
    (D : ∀t<T, HasDerivAt u (du t) t)
    (DD : ∀t<T, HasDerivAt du ((n^2-2*p t)*u t+g t) t)
    (E : ∀t<T, HasDerivAt v (dv t) t)
    (EE : ∀t<T, HasDerivAt dv ((n^2-2*p t)*v t+g t) t)
    (bu : ∀t≤T, |u t|≤Mu) (bv : ∀t≤T, |v t|≤Mv)
    (trace : u T=v T) : ∀t≤T, u t=v t := by
  have Hd : ∀t<T, HasDerivAt (fun x => u x-v x) (du t-dv t) t :=
    fun t ht => (D t ht).sub (E t ht)
  have Hdd : ∀t<T, HasDerivAt (fun x => du x-dv x)
      ((n^2-2*p t)*(u t-v t)) t := by
    intro t ht
    convert (DD t ht).sub (EE t ht) using 1
    ring
  have B : ∀t≤T, |u t-v t|≤Mu+Mv := fun t ht =>
    (abs_sub _ _).trans (add_le_add (bu t ht) (bv t ht))
  have H := ModalInterior.high_zero hn (cu.sub cv) Hd Hdd B (sub_eq_zero.mpr trace)
  exact fun t ht => sub_eq_zero.mp (H t ht)

/-- Identification with the actual R10 inverse from only the interior ODE. -/
theorem unique {n T Mu Mg : ℝ} (hn : 2≤n) (hMg : 0≤Mg)
    {u du g : ℝ → ℝ} (hg : Continuous g) (bg : ∀t≤T, |g t|≤Mg)
    (cu : ContinuousOn u (Iic T))
    (D : ∀t<T, HasDerivAt u (du t) t)
    (DD : ∀t<T, HasDerivAt du ((n^2-2*p t)*u t+g t) t)
    (bu : ∀t≤T, |u t|≤Mu) (trace : u T=0) :
    ∀t≤T, u t=PDELibNextR10.HighHalfLine.inverse T n g t := by
  have hn1 : 1<n := by linarith
  apply same_source hn1 cu
    (PDELibNextR10.HighHalfLine.inverse_continuous T n hg).continuousOn D DD
    (fun t _ => PDELibNextR10.HighHalfLine.inverse_deriv T n t hg)
    (fun t _ => PDELibNextR10.HighHalfLine.inverse_second_deriv hn1 T t hg)
    bu (fun t ht => PDELibNextR10.HighHalfLine.inverse_bound hn ht hMg hg bg)
  rw [trace,PDELibNextR10.HighHalfLine.trace hn1 T g]

end PDELibNextR20.ModalInteriorHigh
