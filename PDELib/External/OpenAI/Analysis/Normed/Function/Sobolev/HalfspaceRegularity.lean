module

/-
Adapted from OpenAI math. SPDX-License-Identifier: Apache-2.0
Source: lean/OAI/Analysis/Normed/Function/Sobolev/HalfspaceRegularity.lean
Pinned commit: 4eaee87548250b2682affda7d05d947c05554bae
Import/visibility/namespace changes and any API repairs are recorded in provenance.
-/

public import PDELib.External.OpenAI.Analysis.Normed.Function.Sobolev.HalfspaceEmbedding
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.Halfspace.Family

@[expose] public section

open Set Filter _root_.MeasureTheory
open scoped ContDiff
noncomputable section
namespace PDELib.External.OpenAI.Analysis.Normed.Function.Sobolev

open PDELib.External.OpenAI.Analysis.PDE.Weak PDELib.External.OpenAI.Analysis.PDE.Variational

/-- A true weak Dirichlet solution with smooth coefficients and load has
representatives of every finite differentiability order across the flat
boundary, locally agreeing with the solution on the open halfspace. -/
theorem halfspace_weak_solution_contDiff_representative
    {m : ℕ} (k : Fin (m + 1))
    (A : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    (q : ℕ) {U : Set (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hell : ∀x ∈ U, ∀z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : PDELib.External.OpenAI.Analysis.PDE.Weak.H1Pair m) (hp : p ∈ PDELib.External.OpenAI.Analysis.PDE.Weak.H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐx, x ∈ {x | 0 < x k} ∩ U → f x = g x)
    (he : PDELib.External.OpenAI.Analysis.PDE.Weak.WeakDivergenceEquation ({x | 0 < x k} ∩ U) (fun x ↦ A x (p.2 x)) f)
    {x₀ : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃(V : Set (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)) (w : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ContDiff ℝ q w ∧
      ∀ᵐx, x ∈ {x | 0 < x k} ∩ V → p.1 x = w x := by
  obtain ⟨V,K,F,hV,hxV,hVU,hK,_hKU,hFeq,hFs,hFd⟩ :=
    PDELib.External.OpenAI.Analysis.PDE.Weak.halfspace_smooth_derivative_family k A hA hlam (m + q) hU hell p hp f g hg hfg he hx₀
  obtain ⟨w,hw,hweq⟩ := exists_contDiff_halfspace_representative_of_compact_L2_derivatives
    k (show m + 1 + q < m + q + 2 by omega) F hK hFs hFd
  refine ⟨V,w,hV,hxV,hVU,hw,?_⟩
  filter_upwards [hFeq,hweq] with x hxF hxw
  intro hx
  exact (hxF hx.2).symm.trans (hxw hx.1)

end PDELib.External.OpenAI.Analysis.Normed.Function.Sobolev
