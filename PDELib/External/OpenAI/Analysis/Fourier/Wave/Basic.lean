module

/-
Adapted from OpenAI math. SPDX-License-Identifier: Apache-2.0
Source: lean/OAI/Analysis/Fourier/Wave/Basic.lean
Pinned commit: 4eaee87548250b2682affda7d05d947c05554bae
Import/visibility/namespace changes and any API repairs are recorded in provenance.
-/

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic.NormNum

@[expose] public section

open _root_.MeasureTheory FourierTransform
open scoped Real
noncomputable section
namespace PDELib.External.OpenAI.Analysis.Fourier.Wave

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev WaveL2 (n : ℕ) := Lp (α := Space n) ℂ 2

end PDELib.External.OpenAI.Analysis.Fourier.Wave
