module

public import PDELib.External.DifferentialGeometry.Analysis.Schauder.Elliptic.VariableCoefficient.BallInterior

/-! # Interior Schauder estimate for a variable nondivergence operator

量化变系数非散度型算子的内部二阶 Hölder 估计。取同心球 ρ < r < R，假设系数矩阵
在中心正定、系数在外球有界且 Hölder 连续。对已经有界且有 Hölder 二阶导数的经典解，
冻结系数误差严格小于 1 时，内闭球上二阶 Hölder 规范受给定数据控制。
The right-hand side is explicit and independent of the input bound on the Hessian.
The proof is due to the contributors to qinz1yang/differential-geometry at
7a48598d35109aa99d1cc678e2724c213cdf4ff3 (Apache-2.0). -/

@[expose] public section

open scoped BoundedContinuousFunction NNReal
open PDELib.External.DifferentialGeometry.Analysis.Schauder
namespace PDELib.Elliptic.VariableSchauder

/-- The Euclidean domain indexed by a finite coordinate type. -/
abbrev E (n : Type*) [Fintype n] := EuclideanSpace ℝ n

variable {n F : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- 变系数椭圆方程在同心内球上的 Schauder 先验估计。
Quantitative local bound on the second-order Hölder gauge. -/
theorem ball_interior
    {center : E n} {rho r R : ℝ}
    (hrho : 0 ≤ rho) (hrhor : rho < r) (hrR : r < R)
    {alpha Kf Kdu Ku Kd2u Md2u : ℝ≥0}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (a : n → n → BoundedContinuousFunction (E n) ℝ)
    (hA : Matrix.PosDef (fun i j ↦ a i j center))
    (f u : BoundedContinuousFunction (E n) F)
    (du : BoundedContinuousFunction (E n) (E n →L[ℝ] F))
    (d2u : BoundedContinuousFunction (E n)
      (E n →L[ℝ] E n →L[ℝ] F))
    (hu : ∀ x, HasFDerivAt (u : E n → F) (du x) x)
    (hdu : ∀ x,
      HasFDerivAt (du : E n → E n →L[ℝ] F) (d2u x) x)
    (hsource : ∀ x ∈ Metric.ball center R,
      variableMatrixLap a d2u x = f x)
    (A Ka : n → n → ℝ≥0)
    (ha : ∀ i j, HolderWith (Ka i j) alpha
      ((Metric.ball center R).domRestrict (a i j : E n → ℝ)))
    (haNorm : ∀ i j x, x ∈ Metric.ball center R →
      ‖a i j x‖ ≤ A i j)
    (hfHolder : HolderWith Kf alpha (f : E n → F))
    (hduHolder : HolderWith Kdu alpha
      (du : E n → E n →L[ℝ] F))
    (huHolder : HolderWith Ku alpha (u : E n → F))
    (hd2uHolder : HolderWith Kd2u alpha
      (d2u : E n → E n →L[ℝ] E n →L[ℝ] F))
    (hd2uNorm : ∀ x, ‖d2u x‖ ≤ Md2u)
    (hsmall : spdLaplacianSchauderDefectConst
      (fun i j ↦ a i j center) hA alpha
        (∑ i, ∑ j,
          (holderBallOscillationConst R alpha (Ka i j) + Ka i j))
        (∑ i, ∑ j, holderBallOscillationConst R alpha (Ka i j)) < 1) :
    eContDiffHolderGaugeOn 2 alpha (Metric.closedBall center rho)
        (u : E n → F) ≤
      variableBallInteriorSchauderConst center (hrho.trans hrhor.le) hrR
        a center hA alpha A Ka
        (fun i j ↦ holderBallOscillationConst R alpha (Ka i j))
        Kf Kdu
        (ballCutoffFDeriv2HolderConst center (hrho.trans hrhor.le) hrR)
        Ku f u du :=
  variable_coefficient_ball_interior_schauder_estimate_of_small_coefficient_oscillation
    hrho hrhor hrR halpha0 halpha1 a hA f u du d2u hu hdu hsource A Ka ha haNorm
    hfHolder hduHolder huHolder hd2uHolder hd2uNorm hsmall

end PDELib.Elliptic.VariableSchauder
