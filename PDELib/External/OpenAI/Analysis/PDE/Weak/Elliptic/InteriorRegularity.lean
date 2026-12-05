module

/-
Adapted from OpenAI math. SPDX-License-Identifier: Apache-2.0
Source: lean/OAI/Analysis/PDE/Weak/Elliptic/InteriorRegularity.lean
Pinned commit: 4eaee87548250b2682affda7d05d947c05554bae
Import/visibility/namespace changes and any API repairs are recorded in provenance.
-/

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.RegularSource

@[expose] public section

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace PDELib.External.OpenAI.Analysis.PDE.Weak

open PDELib.External.OpenAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- Every finite level of interior weak regularity follows from the actual
divergence equation, by iterating the difference-quotient energy estimate. -/
theorem interior_regular_near_point
    (A : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m)
    (hA : SmoothBounded A) {lam : ℝ} (hlam : 0 < lam) (k : ℕ)
    {Ω : Set (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m))) (hf : WeakRegularity Ω k f)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    {x : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ V : Set (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧
      H1Regularity V (k + 1) p := by
  induction k generalizing Ω p f with
  | zero =>
    obtain ⟨V, hV, hxV, hsub, hd⟩ := interior_H1_derivatives_near_point
      A (hA.1.of_le (by simp)) hlam hΩ hell p hp f he hx
    refine ⟨V, hV, hxV, hsub, ?_⟩
    intro i
    obtain ⟨q, hq, hdv, hdg⟩ := hd i
    exact ⟨q, hq, hdv, hdg, trivial⟩
  | succ k ih =>
    obtain ⟨U, hU, hxU, hUΩ, hreg⟩ := ih hΩ hell p hp f hf.pred he hx
    have hgradreg := PDELib.External.OpenAI.Analysis.PDE.Weak.H1Regularity.gradient hreg
    choose Q hQ hQv hQg hQr using hreg
    have heU : WeakDivergenceEquation U (fun y ↦ A y (p.2 y)) f :=
      PDELib.External.OpenAI.Analysis.PDE.Variational.weakEquation_congr_on he hUΩ (Eventually.of_forall fun _ _ ↦ rfl)
        (Eventually.of_forall fun _ _ ↦ rfl)
    have hnext (j : Fin (m + 1)) :
        ∃ W : Set (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
          H1Regularity W (k + 1) (Q j) := by
      obtain ⟨fd, hfd, hfdreg⟩ := hf j
      obtain ⟨F, hF, heF⟩ := differentiated_equation_regular A hA p.2
        (fun i ↦ (Q i).2) hQg hgradreg.pred (fun i ↦ (hQr i).gradient)
        f fd (hfdreg.mono_domain hUΩ) j (hfd.mono volume hUΩ) heU
      exact ih hU (fun y hy z ↦ hell y (hUΩ hy) z) (Q j) (hQ j) F hF heF hxU
    choose W hW hxW hWU hWr using hnext
    let V := U ∩ ⋂ j, W j
    have hVU : V ⊆ U := inter_subset_left
    have hVW (j : Fin (m + 1)) : V ⊆ W j := fun y hy ↦ mem_iInter.mp hy.2 j
    refine ⟨V, hU.inter (isOpen_iInter_of_finite hW), ⟨hxU, mem_iInter.mpr hxW⟩,
      hVU.trans hUΩ, ?_⟩
    intro j
    exact ⟨Q j, hQ j, (hQv j).mono volume hVU, (hQg j).mono volume hVU,
      (hWr j).mono_domain (hVW j)⟩

end PDELib.External.OpenAI.Analysis.PDE.Weak
