module

/-
Adapted from OpenAI math. SPDX-License-Identifier: Apache-2.0
Source: lean/OAI/Analysis/PDE/Weak/Boundary/Weak/Coordinates.lean
Pinned commit: 4eaee87548250b2682affda7d05d947c05554bae
Import/visibility/namespace changes and any API repairs are recorded in provenance.
-/

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.Weak.Pullback
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.TestSupport

@[expose] public section

/-! Identification of coordinate-gradient weak equations with the
coordinate-free flux equation used for boundary changes of variables. -/

noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace PDELib.External.OpenAI.Analysis.PDE.Weak

open PDELib.External.OpenAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem fderiv_eq_cellGradient_pairing (u : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (x : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m) (v : PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m) :
    fderiv ℝ u x (WithLp.ofLp v) = inner ℝ v (PDELib.External.OpenAI.Analysis.PDE.Variational.cellGradient u x) := by
  have hv : WithLp.ofLp v = ∑ i : Fin (m + 1), v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp [PiLp.inner_apply, PDELib.External.OpenAI.Analysis.PDE.Variational.cellGradient, RCLike.inner_apply, mul_comm]

theorem weakDivergenceEquation_iff_weakFluxEquation
    (Ω : Set (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)) (H : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m)
    (f : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) :
    WeakDivergenceEquation Ω H f ↔
      WeakFluxEquation volume Ω (fun x => WithLp.ofLp (H x)) f := by
  unfold WeakDivergenceEquation WeakFluxEquation
  simp only [fderiv_eq_cellGradient_pairing]

end PDELib.External.OpenAI.Analysis.PDE.Weak
