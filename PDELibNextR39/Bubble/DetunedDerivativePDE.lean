import PDELibNextR39.Bubble.DetunedSourceCalculus
import PDELibNextR38.Bubble.DetunedPDE

/-!
# The actual load-linearized Dirichlet equation and ambient derivatives

Original private PDELib R39 proofs by OpenAI Codex /root.
The forcing is the genuine positive load times exp(P+w). The derivative of
the correction retains the physical three-moment complement and differentiated
Q multipliers. Zero extension is evaluated by a real continuous linear map,
so pointwise parameter derivatives follow from Banach derivatives without a
claim that a chosen Tietze extension operator is linear. Inherited authors and
licenses retained. Personal research use only; no external transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR39.DetunedDerivativePDE
open PDELibNextR7.MovingProjection
open PDELibNextR26.JacobiOperator
open PDELibNextR36.DomainJacobiBridge
open PDELibNextR25.DomainContinuousExtension
open DetunedSourceCalculus

/-- Evaluation of the actual zero extension is linear, including outside Ω. -/
def zeroEvaluation (D : Domain) (x : ℂ) : C(closure D.region,ℝ) →L[ℝ] ℝ := by
  classical
  exact if hx : x∈closure D.region then ContinuousMap.evalCLM ℝ ⟨x,hx⟩ else 0

theorem zeroEvaluation_apply (D : Domain) (x : ℂ) (u : C(closure D.region,ℝ)) :
    zeroEvaluation D x u=zeroField D u x := by
  classical
  by_cases hx : x∈closure D.region
  · simp only [zeroEvaluation,dite_eq_left hx,ContinuousMap.evalCLM_apply,
      zeroField_on D u ⟨x,hx⟩]
  · simp only [zeroEvaluation,dite_eq_right hx,zero_apply,zeroField,
      PDELibNextR25.GeneralDomainWeakIdentification.zeroExtension,indicator_of_notMem hx]

/-- A genuine norm derivative of closure fields yields every ambient pointwise
derivative, including the zero Dirichlet boundary and exterior. -/
theorem hasDerivAt_zeroField (D : Domain) {w : ℝ → C(closure D.region,ℝ)}
    {v : C(closure D.region,ℝ)} {σ : ℝ} (hw : HasDerivAt w v σ) (x : ℂ) :
    HasDerivAt (fun t=>zeroField D (w t) x) (zeroField D v x) σ := by
  simpa only [Function.comp_def,zeroEvaluation_apply] using
    (zeroEvaluation D x).hasFDerivAt.comp_hasDerivAt σ hw

theorem parameterField_apply (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) (x : closure D.region) :
    parameterField D hδ hd hsep σ u x=
      PDELibNextR38.DetunedData.load D δ ξ σ*Real.exp (projected D (δ^2) ξ x+u x) := by
  simp only [parameterField,ContinuousMap.mul_apply,PDELibNextR38.DetunedData.coefficientMap_apply,
    PDELibNextR38.DetunedStability.expMap,ContinuousMap.coe_mk,Real.exp_add,mul_assoc]

theorem parameterField_pos (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) (x : closure D.region) :
    0<parameterField D hδ hd hsep σ u x := by
  rw [parameterField_apply]
  exact mul_pos (PDELibNextR38.DetunedData.load_pos D hδ ξ σ) (Real.exp_pos _)

/-- The differentiated fixed-point equation has the actual linearized
potential λσexp(P+w), and its forcing has the positive load-derivative sign. -/
theorem linearized_of_jacobi (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u v : C(closure D.region,ℝ)) (c : Fin 3 → ℝ)
    (hv : IsJacobiSolution D (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ))
      (parameterField D hδ hd hsep σ u+stateField D hδ hd hsep σ u*v+
        PDELibNextR29.SmoothBubbleSource.sourceOperator D hδ ξ c) v) :
    IsJacobiSolution D (parameterField D hδ hd hsep σ u)
      (parameterField D hδ hd hsep σ u+
        PDELibNextR29.SmoothBubbleSource.sourceOperator D hδ ξ c) v := by
  unfold IsJacobiSolution at hv ⊢
  convert hv using 1
  unfold stateField
  ring

end PDELibNextR39.DetunedDerivativePDE
