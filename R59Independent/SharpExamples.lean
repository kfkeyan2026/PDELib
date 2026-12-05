import PDELibNextR59.Coupled.DiskBranch
import PDELibNextR59.Measure.DiskMass
import PDELibNextR59.Benchmark.WeightedInterval

/-! Independent non-author tests of the synchronization threshold, blow-up length scale,
and the physical weighted Dirichlet spectrum. The small and large branches of the scalar
Gelfand equation provide unequal components at the same load in the decoupled system. -/
noncomputable section

open Metric MeasureTheory Real
open PDELibNextR59.Coupled.DiskBranch
open PDELibNextR59.Coupled.Synchronization
open PDELibNextR59.WeightedInterval

namespace R59Independent

theorem concentration_radius {δ : ℝ} (hδ : 0 < δ) :
    (∫ z in ball (0 : ℂ) δ, PDELibNextR59.DiskMass.density δ z) = 4 * π := by
  rw [PDELibNextR59.DiskMass.area_mass hδ hδ]
  field_simp [show δ^2 + δ^2 ≠ 0 by positivity]
  ring

theorem variable_diffusion_with_shift :
    IsLeast (eigenvalues 3 (-(1/6)) 2 5) (5 + π^2/18) := by
  convert isLeast_first (b:=-(1/6)) (q:=5) (by norm_num : (0:ℝ) < 3) (by norm_num)
    (by norm_num : (0:ℝ) < 2) using 1
  dsimp [firstValue]
  ring

theorem decoupled_counterexample :
    ∃ u v : ℂ → ℝ, IsDirichletPair 0 0 1 u v ∧ v 0 < u 0 := by
  obtain ⟨u,v,hu,hv,hlt,_⟩ := two_pairs_at_load 0 0 (by norm_num : (0:ℝ) < 1) (by norm_num)
  refine ⟨u,v,⟨hu.continuous_left,hv.continuous_right,hu.interior_left,hv.interior_right,
    hu.boundary_left,hv.boundary_right,?_,?_⟩,hlt⟩
  · intro x hx
    simpa [row] using hu.equations.1 x hx
  · intro x hx
    simpa [row] using hv.equations.2 x hx

end R59Independent
