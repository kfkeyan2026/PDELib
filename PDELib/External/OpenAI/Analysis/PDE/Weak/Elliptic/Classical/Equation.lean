module

/-
Adapted from OpenAI math. SPDX-License-Identifier: Apache-2.0
Source: lean/OAI/Analysis/PDE/Weak/Elliptic/Classical/Equation.lean
Pinned commit: 4eaee87548250b2682affda7d05d947c05554bae
Import/visibility/namespace changes and any API repairs are recorded in provenance.
-/

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.Classical.Divergence
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.SmoothGradient
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.LocalH2

@[expose] public section

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace PDELib.External.OpenAI.Analysis.PDE.Weak

open PDELib.External.OpenAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem contDiff_one_cellGradient {u : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (PDELib.External.OpenAI.Analysis.PDE.Variational.cellGradient u) := by
  apply (contDiff_piLp 2).mpr
  intro i
  change ContDiff ℝ 1 (fun x ↦ fderiv ℝ u x (Pi.single i 1))
  exact (hu.fderiv_right (by norm_num)).clm_apply contDiff_const

/-- The C² representative of a genuine H¹ weak solution satisfies the
classical elliptic equation at every point, with its actual classical gradient. -/
theorem classical_equation_of_H1_representative
    {Ω : Set (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (A : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ 1 A)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : Continuous g)
    (hfg : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    (u : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ 2 u)
    (hpu : ∀ᵐ x ∂volume, x ∈ Ω → p.1 x = u x) :
    (∀ᵐ x ∂volume, x ∈ Ω → p.2 x = PDELib.External.OpenAI.Analysis.PDE.Variational.cellGradient u x) ∧
      ∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (PDELib.External.OpenAI.Analysis.PDE.Variational.cellGradient u y)) x = g x := by
  have hgrad := PDELib.External.OpenAI.Analysis.PDE.Weak.H1Zero.gradient_eq_of_value_eq hΩ hp u (hu.of_le (by norm_num)) hpu
  refine ⟨hgrad, ?_⟩
  have he' : WeakDivergenceEquation Ω (fun y ↦ A y (PDELib.External.OpenAI.Analysis.PDE.Variational.cellGradient u y)) g := by
    apply PDELib.External.OpenAI.Analysis.PDE.Variational.weakEquation_congr_on he (subset_refl _)
    · filter_upwards [hgrad] with x hx
      intro hxs
      rw [hx hxs]
    · filter_upwards [hfg] with x hx
      exact fun hxs ↦ (hx hxs).symm
  exact he'.classical_eq hΩ (hA.clm_apply (contDiff_one_cellGradient hu)) hg

end PDELib.External.OpenAI.Analysis.PDE.Weak
