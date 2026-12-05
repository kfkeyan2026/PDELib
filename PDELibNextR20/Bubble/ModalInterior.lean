import PDELibNextR19.Bubble.HighUniqueness
import PDELibNextR19.Bubble.ScaleUniqueness
import PDELibNextR19.Bubble.TranslationUniqueness

/-!
# Bounded modal uniqueness with derivatives only in the open half-line

Original private PDELib R20 proofs by OpenAI Codex, 2026. The accepted R19
growth exclusion on shorter half-lines is reused, preserving recorded authorship
and Mathlib acknowledgments. Continuity, rather than any derivative at the outer
endpoint, transports the resulting actual fundamental span to the trace.
No endpoint Wronskian, derivative bound or representation is assumed.
Private research use only; no publication or external transmission.
-/
noncomputable section
open Real Set
namespace PDELibNextR20.ModalInterior
open PDELibBubble.Jacobi (p z)

/-- Compatible spans on all shorter half-lines extend by actual continuity. -/
theorem span_of_local_span {T : ℝ} {u q : ℝ → ℝ}
    (hu : ContinuousOn u (Iic T)) (hq : Continuous q)
    (he : ∃s<T, q s≠0)
    (hl : ∀S<T, ∃A : ℝ, ∀t≤S, u t=A*q t) :
    ∃A : ℝ, ∀t≤T, u t=A*q t := by
  obtain ⟨s,hs,hn⟩ := he
  obtain ⟨A,HA⟩ := hl s hs
  have E : EqOn u (fun t => A*q t) (Iio T) := by
    intro t ht
    obtain ⟨B,HB⟩ := hl (max s t) (max_lt hs ht)
    have B0 : B=A := (mul_right_cancel₀ hn) ((HB s (le_max_left _ _)).symm.trans (HA s le_rfl))
    simpa only [B0] using HB t (le_max_right _ _)
  refine ⟨A,?_⟩
  have EC := E.of_subset_closure hu (hq.const_mul A).continuousOn Iio_subset_Iic_self
    (show Iic T⊆closure (Iio T) by rw [closure_Iio])
  exact EC

/-- High-mode uniqueness requires derivatives only at t<T and a continuous trace. -/
theorem high_zero {n T M : ℝ} (hn : 1<n) {u du : ℝ → ℝ}
    (cu : ContinuousOn u (Iic T))
    (D : ∀x<T, HasDerivAt u (du x) x)
    (DD : ∀x<T, HasDerivAt du ((n^2-2*p x)*u x) x)
    (hb : ∀t≤T, |u t|≤M) (htrace : u T=0) : ∀t≤T, u t=0 := by
  let q := PDELibNextR6.AngularGreen.q n
  have cq : Continuous q := PDELibNextR10.HighHalfLine.q_continuous n
  obtain ⟨A,HA⟩ := span_of_local_span cu cq
    ⟨T-1,by linarith,(PDELibNextR6.AngularGreen.q_positive hn _).ne'⟩ (by
      intro S hS
      refine ⟨u S/q S,fun t ht => ?_⟩
      exact PDELibNextR19.HighUniqueness.bounded_homogeneous_regular hn
        (fun x hx => D x (hx.trans_lt hS))
        (fun x hx => DD x (hx.trans_lt hS))
        (fun x hx => hb x (hx.trans hS.le)) ht)
  have A0 : A=0 := (mul_eq_zero.mp ((HA T le_rfl).symm.trans htrace)).resolve_right
    (PDELibNextR6.AngularGreen.q_positive hn T).ne'
  intro t ht
  simp only [HA t ht,A0,zero_mul]

/-- Scale-mode uniqueness with only interior derivatives and nonresonant trace. -/
theorem scale_zero {T M : ℝ} {u du : ℝ → ℝ} (hz : z T≠0)
    (cu : ContinuousOn u (Iic T))
    (D : ∀x<T, HasDerivAt u (du x) x)
    (DD : ∀x<T, HasDerivAt du (-2*p x*u x) x)
    (hb : ∀t≤T, |u t|≤M) (htrace : u T=0) : ∀t≤T, u t=0 := by
  let s := min (T-1) (-1)
  have hs : s<T := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hn : z s≠0 := by
    have H := PDELibNextR12.ScaleProfile.z_half (T := -s)
      (by dsimp [s];linarith [min_le_right (T-1) (-1)])
    rw [PDELibNextR19.ScaleUniqueness.z_neg] at H
    linarith
  obtain ⟨A,HA⟩ := span_of_local_span cu PDELibBubble.Jacobi.cz ⟨s,hs,hn⟩ (by
    intro S hS
    exact PDELibNextR19.ScaleUniqueness.homogeneous_bounded_span
      (fun x hx => D x (hx.trans_lt hS))
      (fun x hx => DD x (hx.trans_lt hS))
      (fun x hx => hb x (hx.trans hS.le)))
  have A0 : A=0 := (mul_eq_zero.mp ((HA T le_rfl).symm.trans htrace)).resolve_right hz
  intro t ht
  simp only [HA t ht,A0,zero_mul]

/-- Translation-mode uniqueness likewise needs no derivative at the outer trace. -/
theorem translation_zero {T M : ℝ} {u du : ℝ → ℝ}
    (cu : ContinuousOn u (Iic T))
    (D : ∀x<T, HasDerivAt u (du x) x)
    (DD : ∀x<T, HasDerivAt du ((1-2*p x)*u x) x)
    (hb : ∀t≤T, |u t|≤M) (htrace : u T=0) : ∀t≤T, u t=0 := by
  obtain ⟨A,HA⟩ := span_of_local_span cu PDELibNextR7.TranslationGreen.cw
    ⟨T-1,by linarith,(PDELibNextR7.TranslationGreen.w_pos _).ne'⟩ (by
      intro S hS
      exact PDELibNextR19.TranslationUniqueness.homogeneous_bounded_span
        (fun x hx => D x (hx.trans_lt hS))
        (fun x hx => DD x (hx.trans_lt hS))
        (fun x hx => hb x (hx.trans hS.le)))
  have A0 : A=0 := (mul_eq_zero.mp ((HA T le_rfl).symm.trans htrace)).resolve_right
    (PDELibNextR7.TranslationGreen.w_pos T).ne'
  intro t ht
  simp only [HA t ht,A0,zero_mul]

end PDELibNextR20.ModalInterior
