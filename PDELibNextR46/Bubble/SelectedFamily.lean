import PDELibNextR45.Bubble.PhysicalBranch
import PDELibNextR41.Bubble.PhysicalTangentFamily

/-!
# The accepted physical-load family in a common ambient space

Original private PDELib R46 proofs by OpenAI Codex (contributor geometry_coeff_r45).
For each admitted geometry, the construction selects one W from the accepted
R41 theorem and evaluates that same physical-load family at the requested load.
Its multipliers are the original integral-defined reduced coefficients. The
state, estimate, PDE, and tangent inverse all come from that accepted W; no
continuity of the old selection or replacement branch is assumed. Retain all
inherited PDELib, Mathlib, and DifferentialGeometry authors and notices.
Personal research only; no external publication or transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR46.SelectedFamily
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR28.BubbleMomentOperatorParameters (AdmissibleParameter)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR37.ActualComplementCorrection (field)
open PDELibNextR39.NonlinearMultiplierPairing (reduced)
open PDELibNextR40R.PhysicalLoadCalculus (logLoad)
open PDELibNextR38.DetunedStability (expMap)
open PDELibNextR45
open PhysicalEquation (Parameter parameter)
open NonlinearBlock (State stateField)
open PhysicalBranch (IsState)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- The exact old interior physical-load band, including its moving geometry. -/
def AdmissibleSet (D : Domain) (ρ M δ₀ : ℝ) : Set (Parameter D) :=
  {z | z.1.val.val.1<δ₀ ∧ ball z.1.val.val.2 ρ⊆D.region ∧
    matchingLoad D (z.1.val.val.1^2) z.1.val.val.2 *
      Real.exp (-(M*z.1.val.val.1))<z.2 ∧
    z.2<matchingLoad D (z.1.val.val.1^2) z.1.val.val.2 *
      Real.exp (M*z.1.val.val.1)}

/-- Properties inherited from the accepted physical-load family, before proving
any joint continuity of its chosen values in scale, centre, and load. -/
def HasFamily (D : Domain) (ρ M K δ₀ : ℝ) (s : Parameter D → State D) : Prop :=
  ∀ z∈AdmissibleSet D ρ M δ₀,
    0<z.2 ∧ ‖(s z).1‖+‖(s z).2‖≤K*z.1.val.val.1 ∧ IsState D z (s z) ∧
    (PDELibNextR44.AmbientBlock.block D z.1.val.property z.1.val.val.2 z.1.property
      ((parameter D z).2.1*expMap D (stateField D (s z)))).IsInvertible

theorem AdmissibleSet_mono (D : Domain) (ρ M : ℝ) {δ₁ δ₀ : ℝ}
    (hδ : δ₁≤δ₀) : AdmissibleSet D ρ M δ₁⊆AdmissibleSet D ρ M δ₀ :=
  fun _ hz => ⟨hz.1.trans_le hδ,hz.2⟩

theorem HasFamily.mono (D : Domain) {ρ M K δ₁ δ₀ : ℝ}
    {s : Parameter D → State D} (h : HasFamily D ρ M K δ₀ s)
    (hδ : δ₁≤δ₀) : HasFamily D ρ M K δ₁ s :=
  fun z hz => h z (AdmissibleSet_mono D ρ M hδ hz)

/-- One accepted R41 family is selected per geometry. Its original physical
reduced coefficients and all-source inverse supply every stated conclusion. -/
theorem exists_family (D : Domain) {ρ M : ℝ} (hρ : 0<ρ) (hM : 0<M) :
    ∃ K δ₀ : ℝ, 0<K ∧ 0<δ₀ ∧
      ∃ s : Parameter D → State D, HasFamily D ρ M K δ₀ s := by
  classical
  obtain ⟨K,_L,C,δ₀,hK,_hL,_hC,hδ₀,H⟩ :=
    PDELibNextR41.PhysicalTangentFamily.exists_uniform_tangent_family D hρ hM
  let G := {p : AdmissibleParameter D //
    p.val.val.1<δ₀ ∧ ball p.val.val.2 ρ⊆D.region}
  have HG (p : G) := H p.val.val.val.1 p.val.val.property p.val.val.val.2
    p.property.1 p.property.2
  choose hsep hball W HW using HG
  let c : G → ℝ → (Fin 3 → ℝ) := fun p ℓ =>
    reduced D p.val.val.property hρ (hsep p) 1
      (logLoad (matchingLoad D (p.val.val.val.1^2) p.val.val.val.2) ℓ)
      (field D p.val.val.property p.val.val.val.2 (hball p) (W p ℓ))
  let state : G → ℝ → State D := fun p ℓ => ((W p ℓ:zeroTrace D),c p ℓ)
  let s : Parameter D → State D := fun z =>
    if hz : z.1.val.val.1<δ₀ ∧ ball z.1.val.val.2 ρ⊆D.region then
      state ⟨z.1,hz⟩ z.2 else 0
  refine ⟨K,δ₀,hK,hδ₀,s,?_⟩
  intro z hz
  have hgeom : z.1.val.val.1<δ₀ ∧ ball z.1.val.val.2 ρ⊆D.region :=
    ⟨hz.1,hz.2.1⟩
  let p : G := ⟨z.1,hgeom⟩
  have hs : s z=state p z.2 := by simp only [s,dite_eq_left hgeom]; rfl
  obtain ⟨hℓ,hb,_hc,_ho,_hm,hpde,_hbd,_hz,T,hT,_v,_a,_heq,
    _hd,_hcd,_hvb,_hlin,_hpt,_hvc,_hvo,_hvm⟩ := HW p z.2 hz.2.2.1 hz.2.2.2
  rw [hs]
  refine ⟨hℓ,hb,⟨hpde,(W p z.2).property⟩,?_⟩
  change (PDELibNextR44.AmbientBlock.block D z.1.val.property z.1.val.val.2 z.1.property
    (PhysicalCoefficients.coefficient D z.1.val.val z.2*
      expMap D (field D p.val.val.property p.val.val.val.2 (hball p) (W p z.2)))).IsInvertible
  rw [PhysicalEquation.coefficient_mul_exp_eq D z.1.val.property hρ (hsep p)]
  exact ⟨PDELibNextR44.AmbientBlock.equiv D z.1.val.property z.1.val.val.2 z.1.property _ T hT,
    PDELibNextR44.AmbientBlock.equiv_toContinuousLinearMap D z.1.val.property
      z.1.val.val.2 z.1.property _ T hT⟩

end PDELibNextR46.SelectedFamily
