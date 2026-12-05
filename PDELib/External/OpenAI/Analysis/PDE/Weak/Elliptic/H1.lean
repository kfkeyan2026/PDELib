module

/-
Adapted from OpenAI math. SPDX-License-Identifier: Apache-2.0
Source: lean/OAI/Analysis/PDE/Weak/Elliptic/H1.lean
Pinned commit: 4eaee87548250b2682affda7d05d947c05554bae
Import/visibility/namespace changes and any API repairs are recorded in provenance.
-/

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.L2
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.TestSupport

@[expose] public section

/-! The graph closure of genuine compactly supported smooth gradients. -/

noncomputable section
open Set _root_.MeasureTheory
open scoped ContDiff
namespace PDELib.External.OpenAI.Analysis.PDE.Weak

open PDELib.External.OpenAI.Analysis.PDE.Variational

variable {m : ℕ}

abbrev H1Pair (m : ℕ) :=
  Lp ℝ 2 (volume : Measure (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)) ×
    Lp (PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m))

def smoothH1Pair (u : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) : H1Pair m :=
  ⟨(hu.continuous.memLp_of_hasCompactSupport hs).toLp u,
    ((PDELib.External.OpenAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by simp))).memLp_of_hasCompactSupport
      (hasCompactSupport_cellGradient hs)).toLp (PDELib.External.OpenAI.Analysis.PDE.Variational.cellGradient u)⟩

def smoothH1Graph (Ω : Set (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)) : Set (H1Pair m) :=
  {p | ∃ (u : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u),
    tsupport u ⊆ Ω ∧ smoothH1Pair u hu hs = p}

def H1Zero (Ω : Set (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)) : Set (H1Pair m) := closure (smoothH1Graph Ω)

theorem smoothH1Pair_value_ae (u : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) : (smoothH1Pair u hu hs).1 =ᵐ[volume] u :=
  (hu.continuous.memLp_of_hasCompactSupport hs).coeFn_toLp

theorem smoothH1Pair_gradient_ae (u : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) : (smoothH1Pair u hu hs).2 =ᵐ[volume] PDELib.External.OpenAI.Analysis.PDE.Variational.cellGradient u :=
  ((PDELib.External.OpenAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by simp))).memLp_of_hasCompactSupport
      (hasCompactSupport_cellGradient hs)).coeFn_toLp

theorem smoothH1Pair_mem_H1Zero {Ω : Set (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)}
    (u : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    (hΩ : tsupport u ⊆ Ω) : smoothH1Pair u hu hs ∈ H1Zero Ω :=
  subset_closure ⟨u, hu, hs, hΩ, rfl⟩

theorem smoothH1Pair_difference_bound (u : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) (j : Fin (m + 1))
    {h : ℝ} (hh : h ≠ 0) :
    ‖differenceQuotientL2 volume (Pi.single j 1) h (smoothH1Pair u hu hs).1‖ ≤
      ‖(smoothH1Pair u hu hs).2‖ := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  let du := fun x ↦ fderiv ℝ u x (Pi.single j 1)
  have hdc : Continuous du := PDELib.External.OpenAI.Analysis.PDE.Green.continuous_directional hu1 (Pi.single j 1)
  have hds : HasCompactSupport du := hs.fderiv_apply (𝕜 := ℝ) _
  have hd : MemLp du 2 volume := hdc.memLp_of_hasCompactSupport hds
  have hg : MemLp (PDELib.External.OpenAI.Analysis.PDE.Variational.cellGradient u) 2 volume :=
    (PDELib.External.OpenAI.Analysis.PDE.Variational.continuous_cellGradient hu1).memLp_of_hasCompactSupport (hasCompactSupport_cellGradient hs)
  refine (norm_differenceQuotientL2_smooth_le volume hu1
    (hu.continuous.memLp_of_hasCompactSupport hs) (Pi.single j 1) hh hd).trans ?_
  change ‖hd.toLp du‖ ≤ ‖hg.toLp (PDELib.External.OpenAI.Analysis.PDE.Variational.cellGradient u)‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PDELib.External.OpenAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral, PDELib.External.OpenAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral]
  apply integral_mono
    ((memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd)
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
  intro x
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (PDELib.External.OpenAI.Analysis.PDE.Variational.cellGradient u x) j) 2

/-- Uniform difference-quotient control survives the actual strong graph
completion. This is not an assumed weak differentiability estimate. -/
theorem H1Zero.difference_bound {Ω : Set (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m}
    (hp : p ∈ H1Zero Ω) (j : Fin (m + 1)) {h : ℝ} (hh : h ≠ 0) :
    ‖differenceQuotientL2 volume (Pi.single j 1) h p.1‖ ≤ ‖p.2‖ := by
  have hc : IsClosed {q : H1Pair m |
      ‖differenceQuotientL2 volume (Pi.single j 1) h q.1‖ ≤ ‖q.2‖} :=
    isClosed_le (((differenceQuotientL2 volume (Pi.single j 1) h).continuous.comp
      continuous_fst).norm) continuous_snd.norm
  apply closure_minimal (s := smoothH1Graph Ω) _ hc hp
  rintro q ⟨u, hu, hs, _, rfl⟩
  exact smoothH1Pair_difference_bound u hu hs j hh

end PDELib.External.OpenAI.Analysis.PDE.Weak
