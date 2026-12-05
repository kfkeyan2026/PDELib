module

/-
Adapted from OpenAI math. SPDX-License-Identifier: Apache-2.0
Source: lean/OAI/Analysis/PDE/Weak/Boundary/Chart/Coefficient.lean
Pinned commit: 4eaee87548250b2682affda7d05d947c05554bae
Import/visibility/namespace changes and any API repairs are recorded in provenance.
-/

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.Chart.Linear
public import PDELib.External.OpenAI.Analysis.PDE.Green.JacobianSmooth
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section

noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace PDELib.External.OpenAI.Analysis.PDE.Weak

open PDELib.External.OpenAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem contDiff_chartGradientMap {G : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (chartGradientMap G) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  have hp : ContDiff ℝ ∞ (fun x => ContinuousLinearMap.pi (fun i : Fin (m+1) =>
      innerSL ℝ (WithLp.toLp 2 (fderiv ℝ G x (Pi.single i 1))))) :=
    (ContinuousLinearMap.piEquivL ℝ (PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m) (fun _ : Fin (m+1) => ℝ)).contDiff.comp
      (by
        apply contDiff_pi.mpr
        intro i
        exact (innerSL ℝ : PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ).contDiff.comp
          (by fun_prop))
  unfold chartGradientMap
  fun_prop

/-- The genuine symmetric divergence-form coefficient transported through
a chart. The scalar weight will be the absolute Jacobian locally. -/
def chartCoefficient (A : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m)
    (G P : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m) (w : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (y : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m) : PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m :=
  w y • (chartGradientMap P (G y)).adjoint.comp
    ((A (G y)).comp (chartGradientMap P (G y)))

theorem chartCoefficient_form (A : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m)
    (G P : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m) (w : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (y : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m) (v : PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m) :
    inner ℝ (chartCoefficient A G P w y v) v =
      w y * inner ℝ (A (G y) (chartGradientMap P (G y) v))
        (chartGradientMap P (G y) v) := by
  simp only [chartCoefficient, smul_apply, ContinuousLinearMap.comp_apply,
    real_inner_smul_left]
  rw [ContinuousLinearMap.adjoint_inner_left]

theorem contDiff_chartCoefficient
    {A : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m}
    {G P : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m} {w : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hA : ContDiff ℝ ∞ A) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (chartCoefficient A G P w) := by
  have hC := (contDiff_chartGradientMap hP).comp hG
  have hCA : ContDiff ℝ ∞ (fun y => (chartGradientMap P (G y)).adjoint) :=
    (ContinuousLinearMap.adjoint : (PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m) ≃ₗᵢ[ℝ]
      (PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m)).contDiff.comp hC
  unfold chartCoefficient
  fun_prop

theorem contDiff_chartJacobian {G : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (fun y => (fderiv ℝ G y).det) :=
  (PDELib.External.OpenAI.Analysis.PDE.Green.contDiff_continuousLinearMap_det (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m) ∞).comp
    (hG.fderiv_right (by simp))

end PDELib.External.OpenAI.Analysis.PDE.Weak
