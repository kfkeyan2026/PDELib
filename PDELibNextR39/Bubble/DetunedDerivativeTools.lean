import PDELibNextR39.Bubble.DetunedSourceCalculus
import PDELibNextR39.Bubble.ContractingDerivative
import PDELibNextR38.Bubble.DetunedCorrectionFamily

/-!
# Actual complement inclusion and local load-family calculus

Original private PDELib R39 proofs by OpenAI Codex (contributor derivative_r39).
The physical complement is embedded into its actual continuous-field space.
An already constructed interval family is extended only to state local
derivatives; all claims are at interior parameter values. Inherited authors
and licenses retained. Personal research use only.
-/
noncomputable section
open Set Metric Filter
open scoped Topology NNReal
namespace PDELibNextR39.DetunedDerivativeTools
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR37.ActualComplementCorrection (field)

def intervalExtension {E : Type*} [Zero E] (a : ℝ)
    (w : {σ : ℝ // |σ|≤a} → E) (σ : ℝ) : E :=
  if h : |σ|≤a then w ⟨σ,h⟩ else 0

@[simp] theorem intervalExtension_on {E : Type*} [Zero E] (a : ℝ)
    (w : {σ : ℝ // |σ|≤a} → E) (σ : ℝ) (hσ : |σ|≤a) :
    intervalExtension a w σ=w ⟨σ,hσ⟩ := by simp [intervalExtension,hσ]

theorem admissible_nhds {a σ : ℝ} (hσ : |σ|<a) :
    {t : ℝ | |t|≤a}∈𝓝 σ := by
  exact Filter.mem_of_superset ((isOpen_lt continuous_abs continuous_const).mem_nhds hσ)
    (fun t (h : |t|<a)=>(show |t|≤a from h.le))

theorem intervalExtension_continuousAt {E : Type*} [NormedAddCommGroup E]
    {a L σ : ℝ} (hL : 0≤L) (hσ : |σ|<a)
    (w : {σ : ℝ // |σ|≤a} → E)
    (hlip : ∀s t,‖w s-w t‖≤L*|s.val-t.val|) :
    ContinuousAt (intervalExtension a w) σ := by
  have H : LipschitzOnWith ⟨L,hL⟩ (intervalExtension a w) {t : ℝ | |t|≤a} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    change dist (intervalExtension a w s) (intervalExtension a w t)≤L*dist s t
    simpa only [dist_eq_norm,Real.norm_eq_abs,intervalExtension_on a w s hs,
      intervalExtension_on a w t ht] using hlip ⟨s,hs⟩ ⟨t,ht⟩
  exact (H.continuousOn σ hσ.le).continuousAt (admissible_nhds hσ)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

def fieldCLM (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    Complement D hδ ξ hball →L[ℝ] C(closure D.region,ℝ) :=
  (zeroTrace D).subtypeL.comp (Complement D hδ ξ hball).subtypeL

@[simp] theorem fieldCLM_apply (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (u : Complement D hδ ξ hball) :
    fieldCLM D hδ ξ hball u=field D hδ ξ hball u := rfl

def sourceDerivative (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (σ : ℝ) (u : Complement D hδ ξ hball) :
    (ℝ×Complement D hδ ξ hball) →L[ℝ] C(closure D.region,ℝ) :=
  (DetunedSourceCalculus.jointDerivative D hδ hd hsep σ (field D hδ ξ hball u)).comp
    ((ContinuousLinearMap.id ℝ ℝ).prodMap (fieldCLM D hδ ξ hball))

@[simp] theorem sourceDerivative_apply (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (σ : ℝ) (u : Complement D hδ ξ hball) (p : ℝ×Complement D hδ ξ hball) :
    sourceDerivative D hδ hd hsep hball σ u p=
      p.1 • DetunedSourceCalculus.parameterField D hδ hd hsep σ (field D hδ ξ hball u)+
      DetunedSourceCalculus.stateField D hδ hd hsep σ (field D hδ ξ hball u)*
        field D hδ ξ hball p.2 := rfl

theorem source_hasStrictFDerivAt (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (σ : ℝ) (u : Complement D hδ ξ hball) :
    HasStrictFDerivAt
      (fun p : ℝ×Complement D hδ ξ hball=>PDELibNextR38.DetunedData.source D hδ hd hsep
        p.1 (field D hδ ξ hball p.2))
      (sourceDerivative D hδ hd hsep hball σ u) (σ,u) := by
  exact (DetunedSourceCalculus.hasStrictFDerivAt_source D hδ hd hsep σ
    (field D hδ ξ hball u)).comp (σ,u)
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (fieldCLM D hδ ξ hball)).hasStrictFDerivAt

end PDELibNextR39.DetunedDerivativeTools
