import PDELibNextR20.Bubble.ModalInterior
import PDELibNextR19.Bubble.ScaleUniqueInverse

/-!
# Actual augmented scale uniqueness with interior derivatives

Original private PDELib R20 proofs by OpenAI Codex, 2026. Adapts the accepted
R19 compact-response and moment argument to actual derivatives only on t<T.
Continuity at the outer trace is explicit; no endpoint slope condition is used.
All inherited PDELib and Mathlib authors are acknowledged. Private research use
only; no external publication or transmission.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR20.ModalInteriorScale
open PDELibBubble.Jacobi
open PDELibNextR12 PDELibNextR13
open ScaleSource (source)
open ScaleResolvent (moment response denominator threshold)

/-- The actual bounded augmented kernel is zero without an endpoint derivative. -/
theorem augmented_zero {T c M : ℝ} {u du : ℝ → ℝ} (hT : threshold ≤ T)
    (cu : ContinuousOn u (Iic T))
    (D : ∀ x < T, HasDerivAt u (du x) x)
    (DD : ∀ x < T, HasDerivAt du (-2*p x*u x-c*source x) x)
    (hb : ∀ t ≤ T, |u t| ≤ M) (htrace : u T = 0) (hm : moment u = 0) :
    c = 0 ∧ ∀ t ≤ T, u t = 0 := by
  have HT : 1 ≤ T := by linarith [ScaleResolvent.threshold_ge_eight]
  have Z : z T ≠ 0 := (ScaleSource.z_pos (by linarith : 0 < T)).ne'
  let w : ℝ → ℝ := fun t => u t+c*response T t
  let dw : ℝ → ℝ := fun t => du t+c*ScaleOrthogonal.inverseSlope T source t
  have DW : ∀ x < T, HasDerivAt w (dw x) x := by
    intro x hx
    exact (D x hx).add ((ScaleOrthogonal.inverse_hasDeriv T x
      ScaleSource.source_continuous).const_mul c)
  have DDW : ∀ x < T, HasDerivAt dw (-2*p x*w x) x := by
    intro x hx
    convert (DD x hx).add ((ScaleOrthogonal.slope_hasDeriv T x
      ScaleSource.source_continuous).const_mul c) using 1
    dsimp [w,ScaleResolvent.response]
    ring
  have BW : ∀ t ≤ T, |w t| ≤ M+|c| *(3*(T+2)*ScaleSource.sourceSize) := by
    intro t ht
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (hb t ht) (mul_le_mul_of_nonneg_left
      (ScaleGrowth.zeroTrace_source_bound HT ht) (abs_nonneg c))
  have WT : w T = 0 := by
    simp [w,ScaleResolvent.response,htrace,PDELibBubble.HalfLine.boundary T source Z]
  have CW : ContinuousOn w (Iic T) := cu.add
    ((continuous_const.mul (ScaleResolvent.response_continuous T)).continuousOn)
  have W0 := ModalInterior.scale_zero Z CW DW DDW BW WT
  have U : ∀ t ≤ T, u t = (-c)*response T t := by
    intro t ht
    have H := W0 t ht
    dsimp [w] at H
    linarith
  have UM : moment u = (-c)*denominator T := by
    calc
      _ = moment (fun t => (-c)*response T t) := PDELibNextR19.ScaleUniqueness.moment_congr
        (fun t ht => U t (ht.2.trans HT))
      _ = (-c)*denominator T := ScaleResolvent.moment_const_mul (-c) (response T)
  have C0 : c = 0 := by
    have P : (-c)*denominator T = 0 := UM.symm.trans hm
    have N := (mul_eq_zero.mp P).resolve_right (ScaleResolvent.denominator_ne hT)
    linarith
  refine ⟨C0, fun t ht => ?_⟩
  simpa only [C0,neg_zero,zero_mul] using U t ht


/-- Same source, trace and actual compact moment determine profile and multiplier. -/
theorem same_source {T c b Mu Mv : ℝ} {g u du v dv : ℝ → ℝ}
    (hT : threshold ≤ T)
    (cu : ContinuousOn u (Iic T)) (cv : ContinuousOn v (Iic T))
    (DU : ∀ x < T, HasDerivAt u (du x) x)
    (DDU : ∀ x < T, HasDerivAt du (g x-2*p x*u x-c*source x) x)
    (DV : ∀ x < T, HasDerivAt v (dv x) x)
    (DDV : ∀ x < T, HasDerivAt dv (g x-2*p x*v x-b*source x) x)
    (BU : ∀ t ≤ T, |u t| ≤ Mu) (BV : ∀ t ≤ T, |v t| ≤ Mv)
    (htrace : u T = v T) (hm : moment u = moment v) :
    c = b ∧ ∀ t ≤ T, u t = v t := by
  have HT : 1 ≤ T := by linarith [ScaleResolvent.threshold_ge_eight]
  have CU : ContinuousOn u (Icc (-1:ℝ) 1) :=
    cu.mono (fun _ ht => ht.2.trans HT)
  have CV : ContinuousOn v (Icc (-1:ℝ) 1) :=
    cv.mono (fun _ ht => ht.2.trans HT)
  have D : ∀ x < T, HasDerivAt (fun t => u t-v t) (du x-dv x) x :=
    fun x hx => (DU x hx).sub (DV x hx)
  have DD : ∀ x < T, HasDerivAt (fun t => du t-dv t)
      (-2*p x*(u x-v x)-(c-b)*source x) x := by
    intro x hx
    convert (DDU x hx).sub (DDV x hx) using 1; ring
  have B : ∀ t ≤ T, |u t-v t| ≤ Mu+Mv :=
    fun t ht => (abs_sub _ _).trans (add_le_add (BU t ht) (BV t ht))
  have Bdry : u T-v T = 0 := sub_eq_zero.mpr htrace
  have Mom : moment (fun t => u t-v t) = 0 := by
    rw [PDELibNextR19.ScaleUniqueness.moment_sub_on CU CV,hm,sub_self]
  obtain ⟨C,U⟩ := augmented_zero hT (cu.sub cv) D DD B Bdry Mom
  exact ⟨sub_eq_zero.mp C,fun t ht => sub_eq_zero.mp (U t ht)⟩


open PDELibBubble.HalfLine (weight)
open ScaleOrthogonal (solution multiplier)

/-- Identification with the actual R13 inverse from the interior equation. -/
theorem unique {T c M : ℝ} {g u du : ℝ → ℝ} (hT : threshold ≤ T)
    (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T))
    (cu : ContinuousOn u (Iic T))
    (D : ∀ x < T, HasDerivAt u (du x) x)
    (DD : ∀ x < T, HasDerivAt du (g x-2*p x*u x-c*source x) x)
    (hb : ∀ t ≤ T, |u t| ≤ M) (htrace : u T = 0) (hm : moment u = 0) :
    c = multiplier T g ∧ ∀ t ≤ T, u t = solution T g t := by
  apply same_source hT cu (ScaleOrthogonal.solution_continuous T hg).continuousOn D DD
    (fun t _ => PDELibNextR19.ScaleUniqueInverse.solution_hasDeriv T t hg)
    (fun t _ => PDELibNextR19.ScaleUniqueInverse.solutionSlope_hasDeriv T t hg) hb
    (fun t ht => ScaleUniform.solution_bound hT ht hg hi)
  · rw [htrace,ScaleOrthogonal.solution_trace hT]
  · rw [hm,ScaleOrthogonal.solution_orthogonal hT hg]


end PDELibNextR20.ModalInteriorScale
