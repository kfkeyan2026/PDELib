module

/- PDELib contributors adapted weak-coordinate-change proof fragments from
OpenAI/math (OpenAI and contributors) to assemble the Jacobian-weighted
inverse frame and its coefficient estimates in PDELib. -/

/- Copyright (c) 2026 PDELib contributors. SPDX-License-Identifier: Apache-2.0 -/

public import PDELib.FunctionSpaces.WeakDerivative.CoordinatePiola
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.Chart.Coefficient

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak

namespace PDELib.FunctionSpaces.WeakDerivative

variable {m : ℕ}

/-- The Jacobian-weighted inverse differential columns. -/
def pullbackFrame (G P : CellCoordinates m → CellCoordinates m)
    (w : CellCoordinates m → ℝ) (i : Fin (m + 1)) (y : CellCoordinates m) :
    CellCoordinates m := w y • fderiv ℝ P (G y) (Pi.single i 1)

/-- Globally smooth frame coefficients. Squaring the inverse determinant avoids
division by a Jacobian which may vanish outside the coordinate neighborhood. -/
def pullbackFrameCoefficient (G P : CellCoordinates m → CellCoordinates m)
    (w : CellCoordinates m → ℝ) (k i : Fin (m + 1)) (y : CellCoordinates m) : ℝ :=
    w y * (fderiv ℝ P (G y)).det ^ 2 * (fderiv ℝ G y (Pi.single k 1)) i

theorem contDiff_pullbackFrame
    {G P : CellCoordinates m → CellCoordinates m} {w : CellCoordinates m → ℝ}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P) (hw : ContDiff ℝ ∞ w)
    (i : Fin (m + 1)) : ContDiff ℝ ∞ (pullbackFrame G P w i) := by
  exact hw.smul (((hP.fderiv_right (by simp)).comp hG).clm_apply contDiff_const)

theorem contDiff_pullbackFrameCoefficient
    {G P : CellCoordinates m → CellCoordinates m} {w : CellCoordinates m → ℝ}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P) (hw : ContDiff ℝ ∞ w)
    (k i : Fin (m + 1)) : ContDiff ℝ ∞ (pullbackFrameCoefficient G P w k i) := by
  apply (hw.mul (((contDiff_chartJacobian hP).comp hG).pow 2)).mul
  exact (contDiff_apply ℝ (fun _ : Fin (m + 1) => ℝ) i).comp
    ((hG.fderiv_right (by simp)).clm_apply contDiff_const)

theorem chart_weight_inverse_square
    {U : Set (CellCoordinates m)} (hU : IsOpen U)
    {G P : CellCoordinates m → CellCoordinates m} {w : CellCoordinates m → ℝ}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hPG : ∀ y ∈ U, P (G y) = y)
    (hJ : ∀ y ∈ U, w y = |(fderiv ℝ G y).det|)
    {y : CellCoordinates m} (hy : y ∈ U) :
    w y * w y * (fderiv ℝ P (G y)).det ^ 2 = 1 := by
  have hd := congrArg (fun T : CellCoordinates m →L[ℝ] CellCoordinates m => T.det)
    (chart_fderiv_inverse hU (hG.of_le (by simp)) (hP.of_le (by simp)) hPG hy)
  change LinearMap.det ((fderiv ℝ P (G y)).toLinearMap.comp (fderiv ℝ G y).toLinearMap) =
    LinearMap.det LinearMap.id at hd
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  rw [hJ y hy, ← sq, sq_abs]
  calc
    (fderiv ℝ G y).det ^ 2 * (fderiv ℝ P (G y)).det ^ 2 =
        ((fderiv ℝ P (G y)).det * (fderiv ℝ G y).det) ^ 2 := by ring
    _ = 1 := by rw [hd]; norm_num

theorem pullbackFrameCoefficient_weight
    {U : Set (CellCoordinates m)} (hU : IsOpen U)
    {G P : CellCoordinates m → CellCoordinates m} {w : CellCoordinates m → ℝ}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hPG : ∀ y ∈ U, P (G y) = y)
    (hJ : ∀ y ∈ U, w y = |(fderiv ℝ G y).det|)
    (k i : Fin (m + 1)) {y : CellCoordinates m} (hy : y ∈ U) :
    pullbackFrameCoefficient G P w k i y * w y = (fderiv ℝ G y (Pi.single k 1)) i := by
  have hh := chart_weight_inverse_square hU hG hP hPG hJ hy
  dsimp only [pullbackFrameCoefficient]
  calc
    w y * (fderiv ℝ P (G y)).det ^ 2 * (fderiv ℝ G y (Pi.single k 1)) i * w y =
        (w y * w y * (fderiv ℝ P (G y)).det ^ 2) *
          (fderiv ℝ G y (Pi.single k 1)) i := by ring
    _ = _ := by rw [hh, one_mul]

theorem pullbackFrame_decomposition
    {U : Set (CellCoordinates m)} (hU : IsOpen U)
    {G P : CellCoordinates m → CellCoordinates m} {w : CellCoordinates m → ℝ}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hPG : ∀ y ∈ U, P (G y) = y)
    (hJ : ∀ y ∈ U, w y = |(fderiv ℝ G y).det|)
    (k : Fin (m + 1)) {y : CellCoordinates m} (hy : y ∈ U) :
    (∑ i, pullbackFrameCoefficient G P w k i y • pullbackFrame G P w i y) = Pi.single k 1 := by
  have hi := congrArg (fun T => T (Pi.single k 1))
    (chart_fderiv_inverse hU (hG.of_le (by simp)) (hP.of_le (by simp)) hPG hy)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hi
  have hd : (∑ i, (fderiv ℝ G y (Pi.single k 1)) i • Pi.single i (1 : ℝ)) =
      fderiv ℝ G y (Pi.single k 1) := by
    ext j
    simp [Pi.single_apply]
  calc
    (∑ i, pullbackFrameCoefficient G P w k i y • pullbackFrame G P w i y) =
        ∑ i, (fderiv ℝ G y (Pi.single k 1)) i • fderiv ℝ P (G y) (Pi.single i 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [pullbackFrame, smul_smul, pullbackFrameCoefficient_weight hU hG hP hPG hJ k i hy]
    _ = fderiv ℝ P (G y) (∑ i, (fderiv ℝ G y (Pi.single k 1)) i • Pi.single i 1) := by
      rw [map_sum]
      simp only [map_smul]
    _ = Pi.single k 1 := by rw [hd, hi]

end PDELib.FunctionSpaces.WeakDerivative
