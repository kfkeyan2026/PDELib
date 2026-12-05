import PDELibNextR33.Bubble.WholePlaneWeak
import PDELibNextR33.Bubble.WholeLineModes

/-!
# Complete angular classification of bounded whole-plane weak kernels

Original private PDELib R33 proofs by OpenAI Codex (contributor whole_plane_r33), 2026.
Every mode is an actual physical Fourier integral. The actual Cartesian weak
PDE supplies its differential equation, and physical boundedness supplies its
whole-line bound. The complete modal classification has no outer trace or
coefficient-equation assumption. Inherited PDELib and Mathlib authors are
acknowledged. Personal research use only; no publication or transmission.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR33.WholePlaneModes
open PDELibNextR19.ClassicalFourier
open PDELibNextR19.ClassicalFourierCalculus
open PDELibNextR13.PolarDifferential
open PDELibBubble.Jacobi (p z)
open PDELibNextR7.TranslationGreen (w)

/-- The sine channel at frequency zero is identically zero by its definition. -/
theorem sine_zero (δ : ℝ) (ξ : ℂ) (u : ℂ → ℝ) (t : ℝ) :
    coefficient δ ξ u false 0 t=0 := by
  simp [coefficient,PDELibNextR19.ClassicalFourierCalculus.average,pullback,trig]

/-- The mean Fourier coefficient of the actual weak kernel is a multiple of
its genuine scale profile on the entire logarithmic line. -/
theorem scale_span {δ M : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) (hb : ∀ x, |u x|≤M) (hw : WholePlaneWeak.Equation δ ξ u) :
    ∃ A : ℝ, ∀ t, coefficient δ ξ u true 0 t=A*z t := by
  apply WholeLineModes.scale_span
    (WholePlaneWeak.coefficient_hasDerivAt hδ ξ hu hw true 0)
    (fun t => ?_) (WholePlaneWeak.coefficient_bound hδ ξ hb true 0)
  simpa only [Nat.cast_zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_sub,neg_mul] using
    WholePlaneWeak.coefficient_hasSecondDerivAt hδ ξ hu hw true 0 t

/-- Both actual first angular channels are their genuine translation profiles. -/
theorem translation_span {δ M : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) (hb : ∀ x, |u x|≤M) (hw : WholePlaneWeak.Equation δ ξ u)
    (b : Bool) : ∃ A : ℝ, ∀ t, coefficient δ ξ u b 1 t=A*w t := by
  apply WholeLineModes.translation_span
    (WholePlaneWeak.coefficient_hasDerivAt hδ ξ hu hw b 1)
    (fun t => ?_) (WholePlaneWeak.coefficient_bound hδ ξ hb b 1)
  simpa only [Nat.cast_one,one_pow] using
    WholePlaneWeak.coefficient_hasSecondDerivAt hδ ξ hu hw b 1 t

/-- Every actual frequency at least two vanishes. This conclusion uses the
boundedness of the physical field in both radial directions. -/
theorem high_zero {δ M : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) (hb : ∀ x, |u x|≤M) (hw : WholePlaneWeak.Equation δ ξ u)
    (b : Bool) {n : ℕ} (hn : 2≤n) : ∀ t, coefficient δ ξ u b n t=0 := by
  have hnR : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  exact WholeLineModes.high_zero hnR
    (WholePlaneWeak.coefficient_hasDerivAt hδ ξ hu hw b n)
    (WholePlaneWeak.coefficient_hasSecondDerivAt hδ ξ hu hw b n)
    (WholePlaneWeak.coefficient_bound hδ ξ hb b n)

end PDELibNextR33.WholePlaneModes
