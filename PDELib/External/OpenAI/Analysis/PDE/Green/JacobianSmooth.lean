module

/-
Adapted from OpenAI math. SPDX-License-Identifier: Apache-2.0
Source: lean/OAI/Analysis/PDE/Green/JacobianSmooth.lean
Pinned commit: 4eaee87548250b2682affda7d05d947c05554bae
Import/visibility/namespace changes and any API repairs are recorded in provenance.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

/-! Smoothness of the ordinary real-volume Jacobian on the nonsingular
physical parameter domain. -/

noncomputable section
namespace PDELib.External.OpenAI.Analysis.PDE.Green

open scoped ContDiff Matrix.Norms.Elementwise

theorem contDiff_continuousLinearMap_det (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ∞ω) :
    ContDiff ℝ k (fun L : E →L[ℝ] E => L.det) := by
  classical
  let b := Module.finBasis ℝ E
  let T : (E →L[ℝ] E) →L[ℝ]
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have he (L : E →L[ℝ] E) : L.det = (T L).det := by
    exact (LinearMap.det_toMatrix b L.toLinearMap).symm
  simp_rw [he, Matrix.det_apply]
  apply ContDiff.sum
  intro σ _
  simp only [Units.smul_def, zsmul_eq_mul]
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact (contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) (σ i) i).comp T.contDiff

end PDELib.External.OpenAI.Analysis.PDE.Green
