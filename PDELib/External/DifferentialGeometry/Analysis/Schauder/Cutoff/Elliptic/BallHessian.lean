module

/- Source: qinz1yang/differential-geometry at 7a48598d35109aa99d1cc678e2724c213cdf4ff3 (Apache-2.0).
   PDELib adjusts imports and proof terms for the pinned compiler. See inventory/sources.tsv. -/
public import PDELib.External.DifferentialGeometry.Analysis.Schauder.Cutoff.Elliptic.Ball

@[expose] public section
set_option maxHeartbeats 400000

noncomputable section

open Real
open scoped ContDiff NNReal RealInnerProductSpace

namespace PDELib.External.DifferentialGeometry.Analysis.Schauder

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]

abbrev CutoffHessian (V : Type*) [NormedAddCommGroup V] [NormedSpace Real V] :=
  V →L[Real] V →L[Real] Real

abbrev CutoffThirdDerivative (V : Type*) [NormedAddCommGroup V] [NormedSpace Real V] :=
  V →L[Real] CutoffHessian V

local instance : NormedAddCommGroup (CutoffHessian V) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance : NormedSpace Real (CutoffHessian V) :=
  ContinuousLinearMap.toNormedSpace

local instance : NormedAddCommGroup (CutoffThirdDerivative V) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance : NormedSpace Real (CutoffThirdDerivative V) :=
  ContinuousLinearMap.toNormedSpace

def ballCutoffFDeriv3BoundedContinuousFunction
    (center : V) {r R : Real} (hr : 0 ≤ r) (hrR : r < R) :
    BoundedContinuousFunction V (CutoffThirdDerivative V) :=
  by
    let hess : V → CutoffHessian V := ballCutoffFDeriv2 center r R
    have hs : HasCompactSupport hess := ballCutoffFDeriv2_hasCompactSupport (center := center) hr hrR
    have hd : ContDiff ℝ ∞ hess := ballCutoffFDeriv2_contDiff center r R
    let third : V → CutoffThirdDerivative V := fderiv ℝ hess
    have hc : Continuous third :=
      (hd.fderiv_right (m := ∞) (by simp)).continuous
    have ht : HasCompactSupport third := hs.fderiv ℝ
    exact compactSupportBoundedContinuousFunction third hc ht

@[simp]
theorem ballCutoffFDeriv3BoundedContinuousFunction_apply
    (center : V) {r R : Real} (hr : 0 ≤ r) (hrR : r < R) (x : V) :
    ballCutoffFDeriv3BoundedContinuousFunction center hr hrR x =
      fderiv Real (ballCutoffFDeriv2 center r R) x := rfl

def ballCutoffFDeriv2HolderConst
    (center : V) {r R : Real} (hr : 0 ≤ r) (hrR : r < R) : NNReal :=
  max (2 * Real.toNNReal (ballCutoffFDeriv2Bound r R))
    ‖ballCutoffFDeriv3BoundedContinuousFunction center hr hrR‖₊

theorem ballCutoffFDeriv2_holderWith
    {center : V} {r R : Real} (hr : 0 ≤ r) (hrR : r < R)
    {alpha : NNReal} (halpha0 : 0 ≤ alpha) (halpha1 : alpha ≤ 1) :
    HolderWith (ballCutoffFDeriv2HolderConst center hr hrR) alpha
      (ballCutoffFDeriv2 center r R) := by
  let d3chi := ballCutoffFDeriv3BoundedContinuousFunction center hr hrR
  have hd2chi : ∀ x, HasFDerivAt (ballCutoffFDeriv2 center r R)
      (d3chi x) x := by
    intro x
    change HasFDerivAt (ballCutoffFDeriv2 center r R)
      (fderiv Real (ballCutoffFDeriv2 center r R) x) x
    exact ((ballCutoffFDeriv2_contDiff center r R).differentiable
      (by simp) x).hasFDerivAt
  apply holderWith_of_hasFDerivAt_of_norm_le
    (M := Real.toNNReal (ballCutoffFDeriv2Bound r R))
    (N := ‖d3chi‖₊) halpha0 halpha1 hd2chi
  · intro x
    rw [Real.coe_toNNReal _ (ballCutoffFDeriv2Bound_nonneg hr hrR)]
    exact norm_ballCutoffFDeriv2_le hr hrR x
  · exact fun x ↦ by simpa using d3chi.norm_coe_le_norm x

end PDELib.External.DifferentialGeometry.Analysis.Schauder

end
