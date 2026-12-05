import PDELibNextR19.Bubble.ScaleUniqueness
import PDELibNextR19.Bubble.TranslationUniqueness
import PDELibNextR19.Bubble.HighUniqueness

/-!
# Bounded whole-line classification of the actual Jacobi Fourier channels

Original private PDELib R33 proofs by OpenAI Codex (contributor kernel_gap_r33).
The actual differential equations and a global function bound imply the
complete scale/translation spans and exclusion of every real high frequency
n > 1. Compatible inward classifications are glued by a nonzero evaluation;
outward boundedness then excludes the exponentially growing regular high mode.
No trace, slope bound, endpoint Wronskian, or classification is assumed.
Reuses accepted R19 proofs and their original PDELib/Mathlib authorship.
Personal research use only; no external publication or transmission.
-/
noncomputable section
open Real Set Filter Topology
namespace PDELibNextR33.WholeLineModes
open PDELibBubble.Jacobi (p z)
open PDELibNextR7.TranslationGreen (w)
open PDELibNextR6.AngularGreen (q)

/-- Actual compatible spans on every inward half-line give one global scalar. -/
theorem span_of_halfLine_span {u v : ℝ → ℝ} (he : ∃s, v s≠0)
    (hl : ∀T : ℝ, ∃A : ℝ, ∀t≤T, u t=A*v t) :
    ∃A : ℝ, ∀t, u t=A*v t := by
  obtain ⟨s,hs⟩ := he
  obtain ⟨A,HA⟩ := hl s
  refine ⟨A,fun t => ?_⟩
  obtain ⟨B,HB⟩ := hl (max s t)
  have BA : B=A := mul_right_cancel₀ hs
    ((HB s (le_max_left _ _)).symm.trans (HA s le_rfl))
  simpa only [BA] using HB t (le_max_right _ _)

/-- Every globally bounded scale-channel solution is the genuine scale mode. -/
theorem scale_span {M : ℝ} {u du : ℝ → ℝ}
    (D : ∀t, HasDerivAt u (du t) t)
    (DD : ∀t, HasDerivAt du (-2*p t*u t) t)
    (hb : ∀t, |u t|≤M) : ∃A : ℝ, ∀t, u t=A*z t := by
  apply span_of_halfLine_span
    ⟨1,(PDELibNextR12.ScaleSource.z_pos (by norm_num : (0:ℝ)<1)).ne'⟩
  intro T
  exact PDELibNextR19.ScaleUniqueness.homogeneous_bounded_span
    (fun t _ => D t) (fun t _ => DD t) (fun t _ => hb t)

/-- Every globally bounded first-channel solution is the genuine translation profile. -/
theorem translation_span {M : ℝ} {u du : ℝ → ℝ}
    (D : ∀t, HasDerivAt u (du t) t)
    (DD : ∀t, HasDerivAt du ((1-2*p t)*u t) t)
    (hb : ∀t, |u t|≤M) : ∃A : ℝ, ∀t, u t=A*w t := by
  apply span_of_halfLine_span ⟨0,(PDELibNextR7.TranslationGreen.w_pos 0).ne'⟩
  intro T
  exact PDELibNextR19.TranslationUniqueness.homogeneous_bounded_span
    (fun t _ => D t) (fun t _ => DD t) (fun t _ => hb t)

/-- The actual dilation profile has the nonzero outward limit one. -/
theorem z_outward_limit : Tendsto z atTop (𝓝 1) := by
  have H := PDELibNextR19.HighUniqueness.z_inward_limit.comp tendsto_neg_atTop_atBot
  simpa only [Function.comp_apply,PDELibNextR19.ScaleUniqueness.z_neg,neg_neg] using H.neg

/-- Boundedness alone kills the outward exponentially weighted field. -/
theorem outward_weighted_bounded {n M : ℝ} (hn : 0<n) {u : ℝ → ℝ}
    (hb : ∀t, |u t|≤M) :
    Tendsto (fun t => Real.exp (-n*t)*u t) atTop (𝓝 0) := by
  have H := PDELibNextR19.HighUniqueness.exp_mul_bounded_limit
    (a:=n) (T:=0) (M:=M) hn (u:=fun t => u (-t)) (fun t _ => hb (-t))
  convert H.comp tendsto_neg_atTop_atBot using 1
  funext t
  simp only [Function.comp_apply,mul_neg,neg_mul,neg_neg]

/-- The actual high regular mode has a nonzero outward weighted limit. -/
theorem outward_weighted_regular (n : ℝ) :
    Tendsto (fun t => Real.exp (-n*t)*q n t) atTop (𝓝 (n-1)) := by
  have E (t : ℝ) : Real.exp (-n*t)*q n t=n-z t := by
    unfold q
    rw [←mul_assoc,←Real.exp_add]
    simp
  simp_rw [E]
  exact tendsto_const_nhds.sub z_outward_limit

/-- No nonzero globally bounded homogeneous high angular channel remains.
The actual inward and outward bounds are function bounds, with no slope inputs. -/
theorem high_zero {n M : ℝ} (hn : 1<n) {u du : ℝ → ℝ}
    (D : ∀t, HasDerivAt u (du t) t)
    (DD : ∀t, HasDerivAt du ((n^2-2*p t)*u t) t)
    (hb : ∀t, |u t|≤M) : ∀t, u t=0 := by
  obtain ⟨A,HA⟩ : ∃A : ℝ, ∀t, u t=A*q n t := by
    apply span_of_halfLine_span ⟨0,(PDELibNextR6.AngularGreen.q_positive hn 0).ne'⟩
    intro T
    refine ⟨u T/q n T,fun t ht => ?_⟩
    exact PDELibNextR19.HighUniqueness.bounded_homogeneous_regular hn
      (fun s _ => D s) (fun s _ => DD s) (fun s _ => hb s) ht
  have B := outward_weighted_bounded (by linarith : 0<n) hb
  have E : Tendsto (fun t => Real.exp (-n*t)*u t) atTop (𝓝 (A*(n-1))) := by
    convert (outward_weighted_regular n).const_mul A using 1
    funext t
    rw [HA]
    ring
  have A0 : A=0 := (mul_eq_zero.mp (tendsto_nhds_unique E B)).resolve_right (by linarith)
  intro t
  rw [HA,A0,zero_mul]

end PDELibNextR33.WholeLineModes
