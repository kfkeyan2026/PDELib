import PDELibNextR37.Bubble.ClosedProjectedEstimates
import PDELibNextR37.Bubble.ClosedExponential

/-!
# The actual all-domain projected Gelfand correction source

Original private PDELib R37 proofs by OpenAI Codex (contributor nonlinear_r37).
The closed coefficient/residual estimates come from the actual R23 projected
bubble via the R37 closure bridge. The source has the physical -Δ-B sign and
its balance identity retains matchingLoad times the exponential of the actual
projected background plus correction. No inverse, nonlinear solution or
vanishing multiplier is assumed. Inherited authors/licenses are retained.
Personal research use only.
-/
noncomputable section
open Set Metric
namespace PDELibNextR37.ClosedNonlinearSource
open PDELibNextR7.MovingProjection
open PDELibNextR36.SourceNorm
open ClosedProjectedData ClosedProjectedEstimates

/-- The source used by the actual full-domain Liouville complement solver. -/
def source (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (u : C(closure D.region,ℝ)) : C(closure D.region,ℝ) :=
  ClosedExponential.source D (defectMap D hδ hd hsep) (coefficientMap D hδ hd hsep) u

@[simp] theorem source_zero (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) :
    source D hδ hd hsep 0= -defectMap D hδ hd hsep := by simp [source]

/-- Exact pointwise physical balance, used after the background and weak
correction equations have both been proved. No PDE is asserted by this algebra. -/
theorem source_balance (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (u : C(closure D.region,ℝ)) (x : closure D.region) :
    PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ) x+
      PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ) x*u x+
      source D hδ hd hsep u x=
        matchingLoad D (δ^2) ξ*Real.exp (projected D (δ^2) ξ x+u x) := by
  simp only [source,ClosedExponential.source_apply,defectMap,ContinuousMap.sub_apply,
    coefficientMap_apply,PDELibNextR23.ProjectedCoefficient.potential,Real.exp_add]
  ring

theorem sourceNorm_zero (D : Domain) {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region,‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) :
    sourceNorm D hδ ξ (source D hδ hd hsep 0)≤residualConstant d R r*δ := by
  rw [source_zero,PDELibNextR36.SourceNorm.sourceNorm_neg]
  exact defect_sourceNorm D hδ hδ1 hd hr hsep houter hball

theorem sourceNorm_quadratic (D : Domain) {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region,‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (u : C(closure D.region,ℝ)) (hu : ‖u‖≤1) :
    sourceNorm D hδ ξ (source D hδ hd hsep u)≤
      (residualConstant d R r*δ)*(1+‖u‖)+
        (8+residualConstant d R r*δ)*Real.exp 1*‖u‖^2 :=
  ClosedExponential.source_quadratic_of_bounds D hδ ξ _ _ u
    (defect_sourceNorm D hδ hδ1 hd hr hsep houter hball)
    (coefficient_sourceNorm D hδ hδ1 hd hr hsep houter hball) hu

theorem sourceNorm_difference (D : Domain) {δ d R r θ : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region,‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hθ : 0≤θ) (hθ1 : θ≤1)
    (u v : C(closure D.region,ℝ)) (hu : ‖u‖≤θ) (hv : ‖v‖≤θ) :
    sourceNorm D hδ ξ (source D hδ hd hsep u-source D hδ hd hsep v)≤
      (residualConstant d R r*δ+(8+residualConstant d R r*δ)*Real.exp 1*θ)*‖u-v‖ :=
  ClosedExponential.source_difference_of_bounds D hδ ξ _ _
    (defect_sourceNorm D hδ hδ1 hd hr hsep houter hball)
    (coefficient_sourceNorm D hδ hδ1 hd hr hsep houter hball) hθ hθ1 u v hu hv

end PDELibNextR37.ClosedNonlinearSource
