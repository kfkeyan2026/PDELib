import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# C¹ transfer to the same continuous implicit selection

Original private PDELib R49 proof by OpenAI Codex (contributor selection_r49).
Uses Mathlib's Cⁿ implicit function theorem by Winston Yin (2025), and the
inverse-function Cʳ theorem by Heather Macbeth (2020), Apache 2.0. The selection
is the supplied existing continuous solution, identified locally with the IFT
branch by local uniqueness; no new global selection is substituted. This
abstract transfer is instantiated with the genuine PDE and its proved tangent
inverse in SelectedC1. All inherited notices retained. Personal research only.
-/
noncomputable section
open Filter
open scoped Topology ContDiff
namespace PDELibNextR49.ImplicitSelectionC1

/-- A continuous selection satisfying the same implicit equation near the base
point is C¹ when the actual state derivative is invertible. -/
theorem contDiffAt_of_continuous_selection
    {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : P × E → F) (s : P → E) (p : P)
    (hf : ContDiffAt ℝ 1 f (p,s p))
    (hI : ((fderiv ℝ f (p,s p)).comp (ContinuousLinearMap.inr ℝ P E)).IsInvertible)
    (hs : ContinuousAt s p)
    (heq : ∀ᶠ q in 𝓝 p, f (q,s q)=f (p,s p)) : ContDiffAt ℝ 1 s p := by
  have hn : (1 : ℕ∞ω)≠0 := by norm_num
  let ψ := hf.implicitFunction hn hI
  have hpair : Tendsto (fun q => (q,s q)) (𝓝 p) (𝓝 (p,s p)) :=
    tendsto_id.prodMk_nhds hs
  have hlocal := hpair.eventually (hf.eventually_apply_eq_iff_implicitFunction hn hI)
  have hsame : s =ᶠ[𝓝 p] ψ := by
    filter_upwards [hlocal,heq] with q hq he
    exact (hq.mp he).symm
  exact (hf.contDiffAt_implicitFunction hn hI).congr_of_eventuallyEq hsame

end PDELibNextR49.ImplicitSelectionC1
