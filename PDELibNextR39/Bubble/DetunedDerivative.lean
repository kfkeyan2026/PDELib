import PDELibNextR39.Bubble.DetunedDerivativeTools
import PDELibNextR39.Bubble.DetunedDerivativeBounds

/-!
# Actual derivatives of the load-detuned complement family

Original private PDELib R39 proofs by OpenAI Codex (contributor derivative_r39).
The original full-domain solver, physical source bounds and strict exponential
calculus prove differentiability of the constructed load family. Intermediate
solver bounds are discharged in the final geometric theorem. Only the load
direction at fixed positive scale and centre is differentiated. Inherited
authors and licenses retained. Personal research use only.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace PDELibNextR39.DetunedDerivative
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR37.ActualComplementCorrection (field)
open PDELibNextR37.ComplementContraction
open PDELibNextR36.SourceNorm
open DetunedDerivativeTools

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

def response (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (S : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (w : ℝ → Complement D hδ ξ hball) (σ : ℝ) : Fin 3 → ℝ :=
  (S (PDELibNextR38.DetunedData.source D hδ hd hsep σ (field D hδ ξ hball (w σ)))).2

/-- A derivative of an actual continuous local fixed-point family, including
the coefficients recovered by the same physical solver. -/
theorem exists_derivative_of_solver (D : Domain) {δ d C q σ : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (hC : 0<C) (hq : 0≤q) (hsmall : δ<smallScale C q)
    (S : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hS : ∀f : C(closure D.region,ℝ),‖(S f).1‖+‖(S f).2‖≤C*sourceNorm D hδ ξ f)
    (hE : sourceNorm D hδ ξ (PDELibNextR38.DetunedData.defectMap D hδ hd hsep σ)≤q*δ)
    (hA : sourceNorm D hδ ξ (PDELibNextR38.DetunedData.coefficientMap D hδ hd hsep σ)≤8+q*δ)
    (w : ℝ → Complement D hδ ξ hball) (hw : ‖w σ‖≤radiusFactor C q*δ)
    (hc : ContinuousAt w σ)
    (hfixed : ∀ᶠ t in 𝓝 σ,w t=
      (S (PDELibNextR38.DetunedData.source D hδ hd hsep t (field D hδ ξ hball (w t)))).1) :
    ∃ (v : Complement D hδ ξ hball) (a : Fin 3 → ℝ),
      HasDerivAt w v σ ∧ HasDerivAt (response D hδ hd hsep hball S w) a σ ∧
      (v,a)=S
        (DetunedSourceCalculus.parameterField D hδ hd hsep σ (field D hδ ξ hball (w σ))+
         DetunedSourceCalculus.stateField D hδ hd hsep σ (field D hδ ξ hball (w σ))*
           field D hδ ξ hball v) := by
  let E := Complement D hδ ξ hball
  let L : C(closure D.region,ℝ) →L[ℝ] E := (ContinuousLinearMap.fst ℝ E (Fin 3 → ℝ)).comp S
  let F : ℝ×E → E := fun p=>L (PDELibNextR38.DetunedData.source D hδ hd hsep p.1
    (field D hδ ξ hball p.2))
  let J := sourceDerivative D hδ hd hsep hball σ (w σ)
  let F' := L.comp J
  have hF : HasStrictFDerivAt F F' (σ,w σ) :=
    L.hasStrictFDerivAt.comp (σ,w σ) (source_hasStrictFDerivAt D hδ hd hsep hball σ (w σ))
  obtain ⟨hθ,hθ1,_hz,hLip⟩ := smallScale_bounds hC hq hδ hsmall
  have hhalf : ‖F'.comp (ContinuousLinearMap.inr ℝ ℝ E)‖≤(1/2:ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    simp only [F',L,J,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,
      sourceDerivative_apply,zero_smul,zero_add]
    have HS := hS (DetunedSourceCalculus.stateField D hδ hd hsep σ
      (field D hδ ξ hball (w σ))*field D hδ ξ hball v)
    have HB := DetunedDerivativeBounds.stateDerivative_sourceNorm_bound D hδ hd hsep σ
      (field D hδ ξ hball (w σ)) hE hA hθ.le hθ1 hw (field D hδ ξ hball v)
    calc
      _ ≤ C*sourceNorm D hδ ξ
          (DetunedSourceCalculus.stateField D hδ hd hsep σ
            (field D hδ ξ hball (w σ))*field D hδ ξ hball v) :=
        (le_add_of_nonneg_right (norm_nonneg _)).trans HS
      _ ≤ C*((q*δ+(8+q*δ)*Real.exp 1*(radiusFactor C q*δ))*‖v‖) :=
        mul_le_mul_of_nonneg_left HB hC.le
      _ = (C*(q*δ+(8+q*δ)*Real.exp 1*(radiusFactor C q*δ)))*‖v‖ := by ring
      _ ≤ (1/2:ℝ)*‖v‖ := mul_le_mul_of_nonneg_right hLip (norm_nonneg _)
  obtain ⟨v,hv,Hv⟩ := ContractingDerivative.exists_derivative_of_fixedPoint F w σ F' hF
    (hhalf.trans_lt (by norm_num)) hc hfixed
  let g := J (1,v)
  let a := (S g).2
  have hg : HasDerivAt
      (fun t=>PDELibNextR38.DetunedData.source D hδ hd hsep t (field D hδ ξ hball (w t))) g σ := by
    have Hs := source_hasStrictFDerivAt D hδ hd hsep hball σ (w σ)
    have H := Hs.hasFDerivAt.comp_hasDerivAt σ ((hasDerivAt_id σ).prodMk hv)
    exact H
  have ha : HasDerivAt (response D hδ hd hsep hball S w) a σ :=
    ((ContinuousLinearMap.snd ℝ E (Fin 3 → ℝ)).comp S).hasFDerivAt.comp_hasDerivAt σ hg
  refine ⟨v,a,hv,ha,?_⟩
  have hp : (v,a)=S g := Prod.ext Hv rfl
  simpa only [g,J,sourceDerivative_apply,one_smul] using hp

end PDELibNextR39.DetunedDerivative
