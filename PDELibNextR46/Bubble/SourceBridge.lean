import PDELibNextR45.Bubble.PhysicalBranch
import PDELibNextR38.Bubble.DetunedData
import PDELibNextR40R.Bubble.PhysicalLoadCalculus

/-!
# Exact conversion of the physical nonlinear state and the original Jacobi source

Original private PDELib R46 proofs by OpenAI Codex (contributor source_bridge_r46).
The actual source balance of the detuned projected bubble identifies the
original weak PDE with the original Jacobi-B correction equation in both
directions. The original three moments and target multiplier sources are
unchanged. Positive physical load is converted by its actual logarithmic
coordinate. No inverse, uniqueness, branch or reduced zero is assumed here.
All inherited authors, sources and licenses are retained. Personal research
only; no external publication or transmission.
-/
noncomputable section
open Set Metric
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR46.SourceBridge
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR26.JacobiOperator (IsJacobiSolution)
open PDELibNextR28.BubbleMomentDomain (momentsZeroTrace)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR37.ActualComplementCorrection (field)
open PDELibNextR38.DetunedData
open PDELibNextR38.DetunedStability (expMap)
open PDELibNextR40R.PhysicalLoadCalculus (logLoad)
open PDELibNextR45.PhysicalBranch (IsState)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- Exact nonlinear source identity, retaining the genuine projected bubble. -/
theorem source_balance_map (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) :
    source D hδ hd hsep σ u +
      PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ)*u =
      PDELibNextR45.PhysicalCoefficients.coefficient D (δ,ξ) (load D δ ξ σ)*
        expMap D u-PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ) := by
  ext x
  have h := source_balance D hδ hd hsep σ u x
  simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.sub_apply,
    PDELibNextR45.PhysicalCoefficients.coefficient_apply D hδ hd hsep,
    expMap,ContinuousMap.coe_mk]
  rw [Real.exp_add] at h
  linarith

/-- Moving the original bubble potential between the two sides of the same
physical weak equation changes no boundary or multiplier source. -/
theorem jacobi_source_iff (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (u : C(closure D.region,ℝ)) (a : Fin 3 → ℝ) :
    IsJacobiSolution D (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ))
      (source D hδ hd hsep σ u+sourceOperator D hδ ξ a) u ↔
    IsJacobiSolution D 0
      (PDELibNextR45.PhysicalCoefficients.coefficient D (δ,ξ) (load D δ ξ σ)*
        expMap D u-PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ)+
        sourceOperator D hδ ξ a) u := by
  unfold IsJacobiSolution
  rw [zero_mul,add_zero]
  rw [add_right_comm (source D hδ hd hsep σ u),source_balance_map D hδ hd hsep]

/-- The original PDE and original moments are exactly the old physical
Jacobi-B nonlinear equation and zero moments. -/
theorem isState_iff_jacobi (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (σ : ℝ) (u : zeroTrace D) (a : Fin 3 → ℝ) :
    IsState D (⟨⟨(δ,ξ),hδ⟩,hball⟩,load D δ ξ σ) (u,a) ↔
      IsJacobiSolution D (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ))
        (source D hδ hd hsep σ (u:C(closure D.region,ℝ))+sourceOperator D hδ ξ a)
        (u:C(closure D.region,ℝ)) ∧
      momentsZeroTrace D hδ ξ hball u=0 := by
  rw [PDELibNextR45.PhysicalBranch.isState_iff_map]
  change PDELibNextR45.NonlinearBlock.map D
    (PDELibNextR45.PhysicalEquation.parameter D (⟨⟨(δ,ξ),hδ⟩,hball⟩,load D δ ξ σ))
      (u,a)=(0,0) ↔ _
  rw [PDELibNextR45.NonlinearBlock.map_eq_iff]
  exact and_congr (jacobi_source_iff D hδ hd hsep σ (u:C(closure D.region,ℝ)) a).symm
    Iff.rfl

/-- On the original complement, the moment equations are already part of the
state type, so the same source conversion is an equivalence of actual PDEs. -/
theorem isState_complement_iff (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (σ : ℝ) (u : Complement D hδ ξ hball) (a : Fin 3 → ℝ) :
    IsState D (⟨⟨(δ,ξ),hδ⟩,hball⟩,load D δ ξ σ) ((u:zeroTrace D),a) ↔
      IsJacobiSolution D (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ))
        (source D hδ hd hsep σ (field D hδ ξ hball u)+sourceOperator D hδ ξ a)
        (field D hδ ξ hball u) := by
  rw [isState_iff_jacobi D hδ hd hsep hball]
  exact and_iff_left u.property

/-- The actual positive load is recovered exactly from its logarithmic detuning. -/
theorem load_logLoad (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {ℓ : ℝ} (hℓ : 0<ℓ) :
    load D δ ξ (logLoad (matchingLoad D (δ^2) ξ) ℓ)=ℓ :=
  PDELibNextR40R.PhysicalLoadCalculus.load_logLoad
    (matchingLoad_positive (sq_pos_of_pos hδ) D ξ) hℓ

/-- The conversion at any positive physical load needs no assumed logarithmic
coordinate identity. -/
theorem isState_physical_iff_jacobi (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    {ℓ : ℝ} (hℓ : 0<ℓ) (u : zeroTrace D) (a : Fin 3 → ℝ) :
    IsState D (⟨⟨(δ,ξ),hδ⟩,hball⟩,ℓ) (u,a) ↔
      IsJacobiSolution D (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ))
        (source D hδ hd hsep (logLoad (matchingLoad D (δ^2) ξ) ℓ)
          (u:C(closure D.region,ℝ))+sourceOperator D hδ ξ a)
        (u:C(closure D.region,ℝ)) ∧
      momentsZeroTrace D hδ ξ hball u=0 := by
  have h := isState_iff_jacobi D hδ hd hsep hball
    (logLoad (matchingLoad D (δ^2) ξ) ℓ) u a
  simpa only [load_logLoad D hδ ξ hℓ] using h

/-- Positive physical-load form of the exact complement equation. -/
theorem isState_physical_complement_iff (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    {ℓ : ℝ} (hℓ : 0<ℓ) (u : Complement D hδ ξ hball) (a : Fin 3 → ℝ) :
    IsState D (⟨⟨(δ,ξ),hδ⟩,hball⟩,ℓ) ((u:zeroTrace D),a) ↔
      IsJacobiSolution D (PDELibNextR28.BubblePotentialParameters.potential D (δ,ξ))
        (source D hδ hd hsep (logLoad (matchingLoad D (δ^2) ξ) ℓ)
          (field D hδ ξ hball u)+sourceOperator D hδ ξ a)
        (field D hδ ξ hball u) := by
  rw [isState_physical_iff_jacobi D hδ hd hsep hball hℓ]
  exact and_iff_left u.property

end PDELibNextR46.SourceBridge
