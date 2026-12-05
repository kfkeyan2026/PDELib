module

public import PDELib.Elliptic.Boundary.PublicH10
public import PDELib.Elliptic.Boundary.SmoothDomains

/-! Boundary H² regularity on the actual Euclidean unit ball, with public H10 input.

The input is the complete public Sobolev space on `Metric.ball 0 1`. The weak
equation and conclusion use its actual weak partials. A coordinate-domain
identity is proved from the Euclidean norm formula; no native H1Zero input or
separate chart is requested from the caller.
-/

@[expose] public noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak
open PDELib.FunctionSpaces.Sobolev
open PDELib.Elliptic.Boundary

namespace PDELib.Examples
variable {m : ℕ}

/-- The usual open unit ball for the Euclidean, rather than the Pi sup, norm. -/
def publicUnitBall (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) := Metric.ball 0 1

theorem isOpen_publicUnitBall (m : ℕ) : IsOpen (publicUnitBall m) := Metric.isOpen_ball

theorem unitBallDefiningFunction_eq_norm_sq (x : CellCoordinates m) :
    unitBallDefiningFunction x = ‖OpenAIBridge.coordinates x‖ ^ 2 - 1 := by
  simp [unitBallDefiningFunction, PiLp.norm_sq_eq_of_L2, OpenAIBridge.coordinates,
    Real.norm_eq_abs]

/-- The native defining function describes exactly the public Euclidean unit ball. -/
theorem coordinateDomain_publicUnitBall :
    OpenAIBridge.coordinateDomain (publicUnitBall m) =
      {x : CellCoordinates m | unitBallDefiningFunction x < 0} := by
  ext x
  simp only [OpenAIBridge.coordinateDomain, publicUnitBall, mem_preimage, Metric.mem_ball,
    dist_zero_right, mem_ofPred_eq, unitBallDefiningFunction_eq_norm_sq]
  constructor <;> intro hx <;> nlinarith [norm_nonneg (OpenAIBridge.coordinates x)]

/-- L² forcing gives genuine Cartesian weak second derivatives at every point
of the unit sphere, starting from public H10 and its own weak equation. -/
theorem publicH10_unitBall_local_cartesianH2
    (u : H10 (isOpen_publicUnitBall m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {W : Set (CellCoordinates m)} (hW : IsOpen W)
    (hell : ∀ z ∈ W, ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ (A z v) v)
    (f : Lp ℝ 2 (volume : Measure (CellCoordinates m)))
    (he : PublicH10Equation (isOpen_publicUnitBall m) u W A f)
    {x : CellCoordinates m} (hx : x ∈ W) (hsphere : ‖OpenAIBridge.coordinates x‖ = 1) :
    ∃ N : Set (CellCoordinates m), IsOpen N ∧ x ∈ N ∧ N ⊆ W ∧
      ∀ j : Fin (m + 1), ∃ d : Lp (CellVectors m) 2 (volume : Measure (CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume
          (OpenAIBridge.coordinateDomain (publicUnitBall m) ∩ N)
          (Pi.single j 1) (publicH10Gradient (isOpen_publicUnitBall m) u) d := by
  have hrx : unitBallDefiningFunction x = 0 := by
    rw [unitBallDefiningFunction_eq_norm_sq, hsphere]
    norm_num
  exact curved_H10_local_cartesianH2 (isOpen_publicUnitBall m) u unitBallDefiningFunction
    contDiff_unitBallDefiningFunction coordinateDomain_publicUnitBall A hA hlam hW hell f he
    hx hrx (unitBall_boundary_fderiv_ne_zero hrx)

end PDELib.Examples
