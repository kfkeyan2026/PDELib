import PDELibNextR36.Bubble.MultiplierPairing
import PDELibNextR36.Bubble.MixedGram

/-!
# The actual widened logarithmic tests identify the multiplier vector

Original private PDELib R36 proofs by OpenAI Codex /root.
The mixed matrix is the physical source/test integral, and the equation is
actual compact-test -Δu-Vu=f+ΣcⱼQⱼ. Source signs and support containment are
proved through the inherited physical weak formulation. Retain all inherited
PDELib, Mathlib and DifferentialGeometry author/license notices. Private only.
-/
noncomputable section
open Set MeasureTheory
namespace PDELibNextR36.AugmentedTestIdentity
open PDELibNextR22.SmoothWeakEquation (C2WeakOn)
open PDELibNextR28.EnergyJacobi (coefficient coefficient_continuous)
open PDELibNextR29.SmoothBubbleSource (source source_continuous)

/-- Every coefficient row is the actual residual/test pairing of the original
augmented weak equation; the equality is not an input. -/
theorem identity {Ω : Set ℂ} {δ T : ℝ} {u f : ℂ → ℝ}
    (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (c : Fin 3 → ℝ)
    (hu : Continuous u) (hf : Continuous f)
    (hw : C2WeakOn Ω u (coefficient δ ξ)
      (fun x=>-(f x+∑j,c j*source hδ ξ j x)))
    (hball : Metric.closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆Ω)
    (i : Fin 3) :
    (∑j,MixedGram.matrix hδ T ξ i j*c j)=
      (∫x,u x*MultiplierPairing.defect (coefficient δ ξ) (MixedGram.test δ T ξ i) x)-
      (∫x,f x*MixedGram.test δ T ξ i x) := by
  have H := MultiplierPairing.identity c hu (coefficient_continuous hδ ξ) hf
    (fun j=>source_continuous hδ ξ j) hw (MixedGram.test_smooth hδ hT ξ i 2)
    (MixedGram.test_compact hδ hT ξ i) ((MixedGram.test_tsupport hδ hT ξ i).trans hball)
  simpa only [MixedGram.matrix,mul_comm] using H

end PDELibNextR36.AugmentedTestIdentity
