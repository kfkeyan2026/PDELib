import PDELibNextR46.Bubble.LargerBall
import PDELibNextR46.Bubble.SourceBridge
import PDELibNextR46.Bubble.SelectedFamily

/-!
# Uniform pair uniqueness in the actual physical-load band

Original private PDELib R46 proofs by OpenAI Codex (contributor larger_unique_r46).
The actual multiplicative load band determines a positive physical load and
its true logarithmic detuning. Original zero moments place each candidate
state in its own genuine complement. The exact source bridge and geometrically
proved larger-ball uniqueness then identify the entire state/multiplier pair.
No continuity, inverse or uniqueness of a selected family is assumed.
Inherited authors, sources and licenses retained. Personal research only;
no external publication or transmission.
-/
noncomputable section
open Set Metric
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR46.PhysicalUniqueness
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR40R.PhysicalLoadCalculus (logLoad abs_logLoad_lt_iff)
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR45.PhysicalBranch (IsState)
open SelectedFamily (AdmissibleSet)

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

/-- Positivity follows from the actual lower physical-band endpoint. -/
theorem load_pos (D : Domain) {ρ M δ₀ : ℝ} {z : Parameter D}
    (hz : z∈AdmissibleSet D ρ M δ₀) : 0<z.2 := by
  have h₀ := matchingLoad_positive (sq_pos_of_pos z.1.val.property) D z.1.val.val.2
  exact (mul_pos h₀ (Real.exp_pos _)).trans hz.2.2.1

/-- The true logarithmic detuning lies in the old allowed interval. -/
theorem logLoad_bound (D : Domain) {ρ M δ₀ : ℝ} {z : Parameter D}
    (hz : z∈AdmissibleSet D ρ M δ₀) :
    |logLoad (matchingLoad D (z.1.val.val.1^2) z.1.val.val.2) z.2|<M*z.1.val.val.1 := by
  have h₀ := matchingLoad_positive (sq_pos_of_pos z.1.val.property) D z.1.val.val.2
  exact (abs_logLoad_lt_iff h₀ (load_pos D hz) _).mpr hz.2.2

/-- Actual nonlinear state and multiplier uniqueness in an arbitrarily enlarged
O(delta) ball, uniformly on the original geometric physical-load band. -/
theorem exists_uniform_state_unique (D : Domain) {ρ M K : ℝ}
    (hρ : 0<ρ) (hM : 0≤M) (hK : 0<K) :
    ∃ R δ₀ : ℝ, K<R ∧ 0<δ₀ ∧
      ∀ z∈AdmissibleSet D ρ M δ₀, ∀ x y : State D,
        ‖x.1‖≤R*z.1.val.val.1 → ‖y.1‖≤R*z.1.val.val.1 →
        IsState D z x → IsState D z y → x=y := by
  obtain ⟨R,δ₀,hKR,hδ₀,H⟩ := LargerBall.exists_uniform_pair_unique D hρ hM hK
  refine ⟨R,δ₀,hKR,hδ₀,?_⟩
  intro z hz x y hxR hyR hx hy
  let hsep := PDELibNextR37.InteriorGeometry.separated D hz.2.1
  let u : Complement D z.1.val.property z.1.val.val.2 z.1.property := ⟨x.1,hx.2⟩
  let v : Complement D z.1.val.property z.1.val.val.2 z.1.property := ⟨y.1,hy.2⟩
  have hu := (SourceBridge.isState_physical_complement_iff D z.1.val.property hρ hsep
    z.1.property (load_pos D hz) u x.2).mp hx
  have hv := (SourceBridge.isState_physical_complement_iff D z.1.val.property hρ hsep
    z.1.property (load_pos D hz) v y.2).mp hy
  have heq := H z.1.val.val.1 z.1.val.property z.1.val.val.2 hz.1 hz.2.1
    hsep z.1.property (logLoad (matchingLoad D (z.1.val.val.1^2) z.1.val.val.2) z.2)
    (logLoad_bound D hz).le u v x.2 y.2 hxR hyR hu hv
  exact congrArg (fun p : Complement D z.1.val.property z.1.val.val.2 z.1.property ×
    (Fin 3 → ℝ) => ((p.1:zeroTrace D),p.2)) heq

end PDELibNextR46.PhysicalUniqueness
