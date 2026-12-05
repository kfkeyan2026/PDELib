import PDELibNextR7.Bubble.ProjectionWeightedResidual

/-! Inverting the leading scale/load matching relation for a prescribed load.
Original private PDELib proofs. This identifies an actual approximate solution
at a prescribed positive Gelfand parameter. It does not solve the remaining
centre equation or the nonlinear corrected scale equation. -/
noncomputable section
open Set Metric Real
namespace PDELibNextR7.MovingProjection

def scaleForLoad (D : Domain) (lam : ℝ) (ξ : ℂ) :=
  lam*Real.exp (regularLift D ξ ξ)/8

theorem scaleForLoad_positive {lam : ℝ} (hlam : 0<lam) (D : Domain) (ξ : ℂ) :
    0<scaleForLoad D lam ξ := by unfold scaleForLoad;positivity

/-- Exact inverse of the leading matching relation, without an existence premise. -/
theorem matchingLoad_scaleForLoad (D : Domain) (lam : ℝ) (ξ : ℂ) :
    matchingLoad D (scaleForLoad D lam ξ) ξ=lam := by
  have E : Real.exp (regularLift D ξ ξ)*Real.exp (-regularLift D ξ ξ)=1 := by
    rw [←Real.exp_add];simp
  unfold matchingLoad scaleForLoad
  linear_combination lam*E

theorem scaleForLoad_bounds {D : Domain} {lam d R : ℝ} {ξ : ℂ}
    (hlam : 0≤lam) (hd : 0<d) (hsep : Separated D d ξ)
    (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R) (hξ : ξ ∈ closure D.region) :
    lam*Real.exp (-regularAmplitude d R)/8≤scaleForLoad D lam ξ ∧
      scaleForLoad D lam ξ≤lam*Real.exp (regularAmplitude d R)/8 := by
  have H := abs_le.mp (regularLift_bound hd hsep houter ξ hξ)
  unfold scaleForLoad
  constructor <;> apply div_le_div_of_nonneg_right _ (by norm_num)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr H.1) hlam
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr H.2) hlam

theorem scaleForLoad_le_one {D : Domain} {lam d R : ℝ} {ξ : ℂ}
    (hlam : 0≤lam) (hd : 0<d) (hsep : Separated D d ξ)
    (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R) (hξ : ξ ∈ closure D.region)
    (hsmall : lam≤8*Real.exp (-regularAmplitude d R)) :
    scaleForLoad D lam ξ≤1 := by
  have E : Real.exp (-regularAmplitude d R)*Real.exp (regularAmplitude d R)=1 := by
    rw [←Real.exp_add];simp
  refine (scaleForLoad_bounds hlam hd hsep houter hξ).2.trans ?_
  have H := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos (regularAmplitude d R)).le
  apply (div_le_one (by norm_num : (0:ℝ)<8)).mpr
  nlinarith

/-- The actual projected approximate solution at a prescribed small positive λ
has the proved physical weighted residual bound. No inverse or reduced root is
assumed or asserted here. -/
theorem prescribed_load_residual {D : Domain} {lam d R r : ℝ} {ξ : ℂ}
    (hlam : 0<lam) (hd : 0<d) (hr : 0<r) (hsep : Separated D d ξ)
    (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R) (hball : closedBall ξ r ⊆ D.region)
    (hsmall : lam≤8*Real.exp (-regularAmplitude d R)) :
    ∀ z ∈ D.region,
      sourceWeight (scaleForLoad D lam ξ) ξ z*
        |-Laplacian.laplacian (projected D (scaleForLoad D lam ξ) ξ) z-
          lam*Real.exp (projected D (scaleForLoad D lam ξ) ξ z)|≤
      residualConstant d R r*Real.sqrt (lam*Real.exp (regularAmplitude d R)/8) := by
  have hξ : ξ ∈ closure D.region := subset_closure (hball (mem_closedBall_self hr.le))
  have ha := scaleForLoad_positive hlam D ξ
  have ha1 := scaleForLoad_le_one hlam.le hd hsep houter hξ hsmall
  have HB := weighted_projected_residual ha ha1 hd hr hsep houter hball
  have HC : 0≤residualConstant d R r := by
    unfold residualConstant exponentCap
    have HM := regularAmplitude_nonneg d R
    positivity
  intro z hz
  have H := HB z hz
  unfold gelfandResidual at H
  rw [matchingLoad_scaleForLoad] at H
  exact H.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (scaleForLoad_bounds hlam.le hd hsep houter hξ).2) HC)

end PDELibNextR7.MovingProjection
