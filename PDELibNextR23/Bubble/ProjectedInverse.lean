import PDELibNextR23.Bubble.ProjectedInverseAlgebra
import PDELibNextR23.Bubble.ProjectedCoefficient

/-!
# Actual full local-disk solver for the general-domain projected potential

Original private PDELib R23 proofs by OpenAI Codex /projected_inverse_r23.
The coefficient is the true matchingLoad*exp(projected) of the existing
Perron construction. Its perturbation norm is derived from geometry and the
actual residual; the inverse is the genuine Neumann-series construction.
No inverse or desired defect estimate is assumed. The PDE solved by its
zero-trace three-moment range is on the contained disk only. Extension by
zero is a coordinate device and is not claimed to solve a global domain PDE.
Inherited PDELib, Mathlib and private research-use notices are retained.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR23.ProjectedInverse
open PDELibNextR7.MovingProjection
open PDELibNextR8.WeightedSource
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16.FullLinear (inverseConstant inverseConstant_nonneg)
open PDELibNextR18

/-- Feedback through the existing genuine full-mode Dirichlet solver. -/
def feedback {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T) : Space D →L[ℝ] Space D :=
  (NonlinearCorrection.operator D hδ ξ hball hrT hT).comp (ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball)

/-- Geometric hypotheses prove the feedback size without an inverse hypothesis. -/
theorem feedback_norm {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T) :
    ‖feedback hδ hδ1 hd hr hsep houter hball hrT hT‖≤ inverseConstant*residualConstant d R r*δ := by
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  have H := mul_le_mul
    (NonlinearCorrection.operator_norm D hδ ξ hball hrT hT)
    (ProjectedCoefficient.perturbation_norm hδ hδ1 hd hr hsep houter hball)
    (norm_nonneg (ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball)) inverseConstant_nonneg
  simpa only [mul_assoc] using H

/-- The actual perturbed continuous linear operator on original source coordinates. -/
def operator {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) : Space D →L[ℝ] Space D :=
  ProjectedInverseAlgebra.solver (NonlinearCorrection.operator D hδ ξ hball hrT hT)
    (ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball)
    (lt_of_le_of_lt ((feedback_norm hδ hδ1 hd hr hsep houter hball hrT hT).trans hsmall) (by norm_num))

theorem operator_fixedpoint {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) :
    operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S=
      (NonlinearCorrection.operator D hδ ξ hball hrT hT) (S+(ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball)
        (operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S)) :=
  ProjectedInverseAlgebra.solver_fixedpoint _ _ _ _

/-- No separate fixed-point or representation hypothesis is needed for the constructed map. -/
theorem operator_eq_iff {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) {S u : Space D} :
    u=operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S ↔
      u=(NonlinearCorrection.operator D hδ ξ hball hrT hT) (S+(ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball) u) :=
  ProjectedInverseAlgebra.solver_iff _ _ ((feedback_norm hδ hδ1 hd hr hsep houter hball hrT hT).trans hsmall)

theorem operator_norm {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) :
    ‖operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall‖≤2*inverseConstant :=
  ProjectedInverseAlgebra.solver_norm _ _ inverseConstant_nonneg
    (NonlinearCorrection.operator_norm D hδ ξ hball hrT hT)
    ((feedback_norm hδ hδ1 hd hr hsep houter hball hrT hT).trans hsmall)

theorem operator_apply_bound {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) :
    ‖operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S‖≤2*inverseConstant*‖S‖ :=
  (operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall).le_of_opNorm_le
    (operator_norm hδ hδ1 hd hr hsep houter hball hrT hT hsmall) S

theorem operator_stability {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S Q : Space D) :
    ‖operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S-
      operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall Q‖≤2*inverseConstant*‖S-Q‖ := by
  rw [←map_sub]
  exact operator_apply_bound hδ hδ1 hd hr hsep houter hball hrT hT hsmall _

/-- A true nonzero original response remains nonzero after the geometric perturbation. -/
theorem operator_ne_zero {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) {S : Space D}
    (hresponse : (NonlinearCorrection.operator D hδ ξ hball hrT hT) S≠0) :
    operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S≠0 :=
  ProjectedInverseAlgebra.solver_ne_zero _ _ _ hresponse

/-- Actual error versus the original whole-bubble solver is first order in δ. -/
theorem operator_base_error {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) :
    ‖operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S-(NonlinearCorrection.operator D hδ ξ hball hrT hT) S‖≤
      2*inverseConstant^2*residualConstant d R r*δ*‖S‖ := by
  have H := ProjectedInverseAlgebra.solver_base_error (NonlinearCorrection.operator D hδ ξ hball hrT hT)
    (ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball) inverseConstant_nonneg
    (NonlinearCorrection.operator_norm D hδ ξ hball hrT hT)
    ((feedback_norm hδ hδ1 hd hr hsep houter hball hrT hT).trans hsmall) S
  apply H.trans
  have hc : 0≤2*inverseConstant := mul_nonneg (by norm_num) inverseConstant_nonneg
  have hN := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (feedback_norm hδ hδ1 hd hr hsep houter hball hrT hT) hc) (norm_nonneg S)
  simpa only [feedback,pow_two,mul_assoc] using hN

/-- The constructed coordinate is the actual full weak field of its adjusted
source on the entire physical closed disk. -/
theorem operator_on {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) (x : D.region)
    (hx : (x:ℂ)∈closedBall ξ (δ*Real.exp T)) :
    operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x=
      PDELibNextR16.FullLinear.fullField D hδ ξ T
        (S+(ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball) (operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S)) hball x := by
  have H := congrArg (fun u : Space D => u x) (operator_fixedpoint hδ hδ1 hd hr hsep houter hball hrT hT hsmall S)
  change operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x=
    ZeroExtension.operator D δ T ξ
      (PDELibNextR17.ComplementSolver.dirichletOperator D hδ ξ hball hrT hT
        (S+(ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball) (operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S))) x at H
  exact H.trans (ZeroExtension.operator_apply_on D δ T ξ _ x hx)

/-- Vanishing away from the contained disk is only a coordinate extension,
not a global weak-PDE assertion. -/
theorem operator_off {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) (x : D.region)
    (hx : (x:ℂ)∉closedBall ξ (δ*Real.exp T)) :
    operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x=0 := by
  have H := congrArg (fun u : Space D => u x) (operator_fixedpoint hδ hδ1 hd hr hsep houter hball hrT hT hsmall S)
  change operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x=
    ZeroExtension.operator D δ T ξ
      (PDELibNextR17.ComplementSolver.dirichletOperator D hδ ξ hball hrT hT
        (S+(ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball) (operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S))) x at H
  exact H.trans (ZeroExtension.operator_apply_off D δ T ξ _ x hx)

end PDELibNextR23.ProjectedInverse
