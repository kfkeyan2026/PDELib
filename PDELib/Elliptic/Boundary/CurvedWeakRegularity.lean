module

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.CurvedRegularity

/-!
# Local regularity at a smooth curved Dirichlet boundary

For a smooth defining function `r` with nonzero derivative at the boundary point,
this interface starts with the genuine `H1Zero {r < 0}` graph closure and the weak
variable-coefficient divergence equation. Smooth coefficients and forcing are
required. For each fixed finite `q >= 2`, it produces a local `C^q` representative
and proves its zero boundary values. Neither a flattening chart nor higher weak
derivatives are input hypotheses.

This does not assert the same conclusion for merely L2 forcing or nonsmooth
boundaries. The original theorem permits a different neighborhood and extension
for each `q`; no single global smooth extension is asserted here.

The source theorem is from OpenAI/math, commit
4eaee87548250b2682affda7d05d947c05554bae, Apache-2.0. This public wrapper preserves
its hypotheses and conclusion; the necessary dependency closure is recorded
separately in the v0.4 source provenance.
-/

@[expose] public noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped ContDiff
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak

namespace PDELib.Elliptic.Boundary

variable {m : ℕ}

/-- A weak zero-Dirichlet solution has a local finite-order classical extension
at every regular point of the smooth level-set boundary. -/
theorem curved_dirichlet_local_Cq
    (r : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (A : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {W : Set (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)} (hW : IsOpen W)
    (hell : ∀ z ∈ W, ∀ v, lam * ‖v‖^2 ≤ inner ℝ (A z v) v)
    (p : H1Pair m) (hp : p ∈ H1Zero {z | r z < 0})
    (g : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (he : WeakDivergenceEquation (W ∩ {z | r z < 0}) (fun z => A z (p.2 z)) g)
    (q : ℕ) (hq : 2 ≤ q) {x : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m}
    (hx : x ∈ W) (hrx : r x = 0) (hreg : fderiv ℝ r x ≠ 0) :
    ∃ (O : Set (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)) (u : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen O ∧ x ∈ O ∧ O ⊆ W ∧ ContDiff ℝ q u ∧
      (∀ᵐ z ∂volume, z ∈ {z | r z < 0} ∩ O → p.1 z = u z) ∧
      (∀ z ∈ O, r z = 0 → u z = 0) := by
  exact curved_boundary_weak_solution_classical r hr A hA hlam hW hell p hp g hg he q hq hx hrx hreg

end PDELib.Elliptic.Boundary
