module

/-
Adapted from OpenAI math. SPDX-License-Identifier: Apache-2.0
Source: lean/OAI/Analysis/PDE/Weak/Boundary/RegularityEntries.lean
Pinned commit: 4eaee87548250b2682affda7d05d947c05554bae
Import/visibility/namespace changes and any API repairs are recorded in provenance.
-/

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.SmoothBounded
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.OperatorEntries

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace PDELib.External.OpenAI.Analysis.PDE.Weak

open PDELib.External.OpenAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem smoothBounded_realOperatorEntry
    {A : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m}
    (hA : SmoothBounded A) (i j : Fin (m+1)) :
    SmoothBounded (fun x => realOperatorEntry (A x) i j) := by
  let pr : PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  let ev : (PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m) →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m :=
    ContinuousLinearMap.apply ℝ (PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m) (EuclideanSpace.single j 1)
  exact hA.map (pr.comp ev)

end PDELib.External.OpenAI.Analysis.PDE.Weak
