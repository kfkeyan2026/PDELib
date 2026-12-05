import PDELibNextR34.Bubble.WeakLimit
import PDELibNextR33.Bubble.WholePlaneComplement

/-!
# Original area moments pass to actual weak-kernel limits

Original private PDELib R34 proofs by OpenAI Codex /root, 2026.
Compact support and actual Lebesgue dominated convergence transport the original
three moments. The limiting PDE is derived from the sequence's physical weak
equations, and R33 then removes the full bounded continuous limiting kernel.
Pointwise convergence and continuity of the limit are explicit here; compactness
is a separate theorem. No inverse estimate or nonlinear branch is claimed.
Retain all inherited PDELib, Mathlib and DifferentialGeometry notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PDELibNextR34.MomentLimit
open PDELibNextR28.BubbleMomentModes
open WeakLimit

/-- The actual three area moments converge; only local uniform bounds enter. -/
theorem moment_tendsto {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (hu : ∀ n, Continuous (u n)) (bu : LocallyBounded u)
    (tu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) (i : Fin 3) :
    Tendsto (fun n => ∫ x,weight δ ξ i x*u n x) atTop
      (𝓝 (∫ x,weight δ ξ i x*v x)) := by
  simpa only [mul_comm] using pairing_tendsto_locallyBounded hu
    (weight_continuous hδ ξ i) (weight_compact hδ ξ i) bu tu

/-- Vanishing moments, even merely asymptotically, remain zero in the limit. -/
theorem zero_moments {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (hu : ∀ n, Continuous (u n)) (bu : LocallyBounded u)
    (tu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hm : ∀ i : Fin 3,Tendsto (fun n => ∫ x,weight δ ξ i x*u n x) atTop (𝓝 0)) :
    ∀ i : Fin 3,(∫ x,weight δ ξ i x*v x)=0 :=
  fun i => tendsto_nhds_unique (moment_tendsto hδ ξ hu bu tu i) (hm i)

/-- The actual limiting weak equation and its zero-kernel conclusion are both
derived. Domain exhaustion, physical bounds and convergence are all explicit. -/
theorem kernel_limit_zero {δ M : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    {Ω : ℕ → Set ℂ} {u V F : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (hΩ : Exhausts Ω) (hu : ∀ n, Continuous (u n))
    (hV : ∀ n, Continuous (V n)) (hF : ∀ n, Continuous (F n))
    (hb : ∀ n x, |u n x| ≤ M) (bV : LocallyBounded V) (bF : LocallyBounded F)
    (hv : Continuous v)
    (tu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (tV : ∀ x, Tendsto (fun n => V n x) atTop
      (𝓝 (Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x))))
    (tF : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 0))
    (hw : ∀ n, PDELibNextR22.SmoothWeakEquation.C2WeakOn (Ω n) (u n) (V n) (F n))
    (hm : ∀ i : Fin 3,Tendsto (fun n => ∫ x,weight δ ξ i x*u n x) atTop (𝓝 0)) :
    v=0 := by
  have hM : 0 ≤ M := (abs_nonneg (u 0 0)).trans (hb 0 0)
  have bu := locallyBounded_of_bound hM hb
  exact PDELibNextR33.WholePlaneComplement.zero_of_moments hδ ξ hv
    (limit_bound hb tu) (bubble_limit ξ hΩ hu hV hF bu bV bF tu tV tF hw)
    (zero_moments hδ ξ hu bu tu hm)

end PDELibNextR34.MomentLimit
