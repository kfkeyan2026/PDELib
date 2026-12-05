import PDELibNextR20.Bubble.ModalInterior
import PDELibNextR19.Bubble.TranslationUniqueInverse

/-!
# Actual augmented translation uniqueness with interior derivatives

Original private PDELib R20 proofs by OpenAI Codex, 2026. Adapts the accepted
R19 compact-response and moment argument to actual derivatives only on t<T.
Continuity at the outer trace is explicit; no endpoint slope condition is used.
All inherited PDELib and Mathlib authors are acknowledged. Private research use
only; no external publication or transmission.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR20.ModalInteriorTranslation
open PDELibBubble.Jacobi (prim p)
open PDELibNextR7.TranslationGreen
open PDELibNextR7.TranslationCutoff (source source_continuous)
open PDELibNextR9.OrthogonalKernel
open PDELibNextR10.OrthogonalUniqueness (responseSlope response_deriv response_second_deriv)
open PDELibNextR10.OrthogonalUniform (beta response_abs_le)

/-- The actual bounded augmented kernel is zero without an endpoint derivative. -/
theorem augmented_zero {T c M : ℝ} {u du : ℝ → ℝ} (hT : 1≤T)
    (cu : ContinuousOn u (Iic T))
    (D : ∀ x<T, HasDerivAt u (du x) x)
    (DD : ∀ x<T, HasDerivAt du ((1-2*p x)*u x-c*source x) x)
    (hb : ∀ t≤T, |u t|≤M) (htrace : u T=0) (hm : pairing u=0) :
    c=0 ∧ ∀ t≤T, u t=0 := by
  let v : ℝ → ℝ := fun t => u t+c*response T t
  let dv : ℝ → ℝ := fun t => du t+c*responseSlope T t
  have DV : ∀ x<T, HasDerivAt v (dv x) x := fun x hx =>
    (D x hx).add ((response_deriv T x).const_mul c)
  have DDV : ∀ x<T, HasDerivAt dv ((1-2*p x)*v x) x := by
    intro x hx
    convert (DD x hx).add ((response_second_deriv T x).const_mul c) using 1
    dsimp [v]
    ring
  have BV : ∀ t≤T, |v t|≤M+|c| *beta T := by
    intro t ht
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (hb t ht) (mul_le_mul_of_nonneg_left (response_abs_le hT ht) (abs_nonneg c))
  have VT : v T=0 := by simp [v,response,htrace,PDELibNextR7.TranslationGreen.trace]
  have CV : ContinuousOn v (Iic T) := cu.add
    ((continuous_const.mul (response_continuous T)).continuousOn)
  have V0 := ModalInterior.translation_zero CV DV DDV BV VT
  have U : ∀ t≤T, u t=(-c)*response T t := by
    intro t ht
    have H := V0 t ht
    dsimp [v] at H
    linarith
  have UM : pairing u=(-c)*responseGram T := by
    calc
      _ = pairing (fun t => (-c)*response T t) := PDELibNextR19.TranslationUniqueness.pairing_congr (fun t ht => U t (ht.2.trans hT))
      _ = (-c)*responseGram T := by
        unfold pairing responseGram prim
        simp only [Pi.mul_apply]
        simp_rw [show ∀ t, source t*((-c)*response T t)=(-c)*(source t*response T t) by intro t;ring]
        exact intervalIntegral.integral_const_mul _ _
  have C0 : c=0 := by
    have N := (mul_eq_zero.mp (UM.symm.trans hm)).resolve_right (responseGram_neg hT).ne
    linarith
  exact ⟨C0,fun t ht => by simpa only [C0,neg_zero,zero_mul] using U t ht⟩


/-- Same source, trace and actual compact moment determine profile and multiplier. -/
theorem same_source {T c b Mu Mv : ℝ} {g u du v dv : ℝ → ℝ} (hT : 1≤T)
    (cu : ContinuousOn u (Iic T)) (cv : ContinuousOn v (Iic T))
    (DU : ∀ x<T, HasDerivAt u (du x) x)
    (DDU : ∀ x<T, HasDerivAt du ((1-2*p x)*u x+g x-c*source x) x)
    (DV : ∀ x<T, HasDerivAt v (dv x) x)
    (DDV : ∀ x<T, HasDerivAt dv ((1-2*p x)*v x+g x-b*source x) x)
    (BU : ∀ t≤T, |u t|≤Mu) (BV : ∀ t≤T, |v t|≤Mv)
    (htrace : u T=v T) (hm : pairing u=pairing v) :
    c=b ∧ ∀ t≤T, u t=v t := by
  have CU : ContinuousOn u (Icc (-1:ℝ) 1) :=
    cu.mono (fun _ ht => ht.2.trans hT)
  have CV : ContinuousOn v (Icc (-1:ℝ) 1) :=
    cv.mono (fun _ ht => ht.2.trans hT)
  have D : ∀ x<T, HasDerivAt (fun t => u t-v t) (du x-dv x) x :=
    fun x hx => (DU x hx).sub (DV x hx)
  have DD : ∀ x<T, HasDerivAt (fun t => du t-dv t)
      ((1-2*p x)*(u x-v x)-(c-b)*source x) x := by
    intro x hx
    convert (DDU x hx).sub (DDV x hx) using 1
    ring
  have B : ∀ t≤T, |u t-v t|≤Mu+Mv :=
    fun t ht => (abs_sub _ _).trans (add_le_add (BU t ht) (BV t ht))
  have Mom : pairing (fun t => u t-v t)=0 := by rw [PDELibNextR19.TranslationUniqueness.pairing_sub_on CU CV,hm,sub_self]
  obtain ⟨C,U⟩ := augmented_zero hT (cu.sub cv) D DD B (sub_eq_zero.mpr htrace) Mom
  exact ⟨sub_eq_zero.mp C,fun t ht => sub_eq_zero.mp (U t ht)⟩


open PDELibNextR9.OrthogonalInverse
open PDELibNextR8.TranslationHalfLine (sourceWeight)

/-- Identification with the actual R9/R10 inverse from the interior equation. -/
theorem unique {T c M : ℝ} {g u du : ℝ → ℝ} (hT : 1≤T)
    (hg : Continuous g) (hi : IntegrableOn (sourceWeight g) (Iic T))
    (cu : ContinuousOn u (Iic T))
    (D : ∀ x<T, HasDerivAt u (du x) x)
    (DD : ∀ x<T, HasDerivAt du ((1-2*p x)*u x+g x-c*source x) x)
    (hb : ∀ t≤T, |u t|≤M) (htrace : u T=0) (hm : pairing u=0) :
    c=coefficient T g ∧ ∀ t≤T, u t=projected T g t := by
  apply same_source hT cu (projected_continuous T hg).continuousOn D DD
    (fun t _ => projected_deriv T t hg)
    (fun t _ => projected_second_deriv T t hg) hb
    (fun t ht => PDELibNextR10.OrthogonalUniform.uniform_bound hT ht hg hi)
  · rw [htrace,PDELibNextR9.OrthogonalInverse.trace]
  · rw [hm,solution_orthogonal hT hg]


end PDELibNextR20.ModalInteriorTranslation
