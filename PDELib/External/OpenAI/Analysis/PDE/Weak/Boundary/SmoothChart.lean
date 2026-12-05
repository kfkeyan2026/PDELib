module

/-
Adapted from OpenAI math. SPDX-License-Identifier: Apache-2.0
Source: lean/OAI/Analysis/PDE/Weak/Boundary/SmoothChart.lean
Pinned commit: 4eaee87548250b2682affda7d05d947c05554bae
Import/visibility/namespace changes and any API repairs are recorded in provenance.
-/

public import PDELib.External.OpenAI.Analysis.PDE.Elliptic.Boundary.SmoothInverse
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.NormalCoordinates

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PDELib.External.OpenAI.Analysis.PDE.Weak

open PDELib.External.OpenAI.Analysis.PDE.Variational PDELib.External.OpenAI.Analysis.PDE.Elliptic

variable {m : ℕ}

/-- A bounded genuine smooth chart taking the positive coordinate
halfspace exactly to the negative side of a regular defining function. -/
theorem exists_smooth_boundary_chart
    (r : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (x : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m) (hreg : fderiv ℝ r x ≠ 0) :
    ∃ (k : Fin (m+1)) (U V : Set (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m))
      (G P : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m),
      IsOpen U ∧ IsOpen V ∧ Bornology.IsBounded U ∧ Bornology.IsBounded V ∧
      0 ∈ U ∧ x ∈ V ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = x ∧ P x = 0 ∧
      MapsTo G U V ∧ MapsTo P V U ∧
      (∀ y ∈ U, P (G y) = y) ∧ (∀ z ∈ V, G (P z) = z) ∧
      (∀ y ∈ U, r (G y) - r x = -y k) := by
  let g := fderiv ℝ r x
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp (PDELib.External.OpenAI.Analysis.PDE.Dirichlet.real_linear_form_range_top g hreg) 1
  let P₀ := PDELib.External.OpenAI.Analysis.PDE.Elliptic.flatteningMap r x g w
  have hP₀ : ContDiff ℝ ∞ P₀ := PDELib.External.OpenAI.Analysis.PDE.Elliptic.contDiff_flatteningMap hr x g w
  have hP₀x : P₀ x = 0 := PDELib.External.OpenAI.Analysis.PDE.Elliptic.flatteningMap_base r x g w
  have hdP₀ : HasFDerivAt P₀ (ContinuousLinearMap.id ℝ (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)) x :=
    PDELib.External.OpenAI.Analysis.PDE.Elliptic.hasFDerivAt_flatteningMap (hr.differentiable (by simp) x).hasFDerivAt w
  obtain ⟨G₀, R, V, hG₀, hR, hV, hVb, hxV, hG₀0, hG₀V, hP₀U, hPG, hGP⟩ :=
    PDELib.External.OpenAI.Analysis.PDE.Elliptic.exists_smooth_inverse_chart P₀ hP₀ x hP₀x hdP₀
  obtain ⟨k, L, hL⟩ := exists_coordinate_normalizer g hreg
  let U : Set (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m) := L.symm ⁻¹' ball 0 R
  let G : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m := fun y => G₀ (L.symm y)
  let P : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m := fun z => L (P₀ z)
  have hUb : Bornology.IsBounded U := by
    apply ((isCompact_closedBall (0 : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m) R).image L.continuous).isBounded.subset
    intro y hy
    exact ⟨L.symm y, ball_subset_closedBall hy, L.apply_symm_apply y⟩
  refine ⟨k, U, V, G, P, isOpen_ball.preimage L.symm.continuous, hV, hUb, hVb,
    ?_, hxV, hG₀.comp L.symm.contDiff, L.contDiff.comp hP₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change L.symm 0 ∈ ball 0 R
    simpa only [map_zero] using (mem_ball_self hR : (0 : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m) ∈ ball 0 R)
  · simpa only [G, map_zero] using hG₀0
  · simp only [P, hP₀x, map_zero]
  · exact fun y hy => hG₀V hy
  · intro z hz
    change L.symm (L (P₀ z)) ∈ ball 0 R
    simpa only [L.symm_apply_apply] using hP₀U hz
  · intro y hy
    change L (P₀ (G₀ (L.symm y))) = y
    rw [hPG _ hy, L.apply_symm_apply]
  · intro z hz
    change G₀ (L.symm (L (P₀ z))) = z
    rw [L.symm_apply_apply, hGP _ hz]
  · intro y hy
    have he := PDELib.External.OpenAI.Analysis.PDE.Elliptic.flatteningMap_level r x g w hw (G₀ (L.symm y))
    change g (P₀ (G₀ (L.symm y))) = r (G y) - r x at he
    rw [hPG _ hy] at he
    have hn := hL (L.symm y)
    rw [L.apply_symm_apply] at hn
    linarith

end PDELib.External.OpenAI.Analysis.PDE.Weak
