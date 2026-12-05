import PDELibNextR17.Bubble.DirichletNormed
import Mathlib.Topology.Algebra.Indicator

/-!
# Actual continuous zero extension from the local Dirichlet disk

Original private PDELib R18 proof by OpenAI Codex /uniqueness_r18.
The accepted R17 Tietze extension is multiplied by the closed-disk indicator.
Actual zero boundary values prove continuity at the circle. Pointwise on/off
identities, not a linearity property of the chosen Tietze extension, establish
the linear map and its norm. Mathlib indicator continuity (PFR contributors,
Apache-2.0) and bounded continuous-function infrastructure are reused.
All inherited authorship and personal research-use restrictions are retained.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR18.ZeroExtension
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8.WeightedSource
open PDELibNextR17

/-- The actual full-plane extension, equal to zero outside the closed disk. -/
def field (δ T : ℝ) (ξ : ℂ) (u : DirichletSpace.Space δ T ξ) : ℂ → ℝ :=
  (closedBall ξ (δ*Real.exp T)).indicator
    (MomentFunctionalBasic.extension ξ (δ*Real.exp T) (u : DirichletSpace.Ambient δ T ξ))

theorem field_on (δ T : ℝ) (ξ : ℂ) (u : DirichletSpace.Space δ T ξ)
    {x : ℂ} (hx : x∈closedBall ξ (δ*Real.exp T)) :
    field δ T ξ u x=(u : DirichletSpace.Ambient δ T ξ) ⟨x,hx⟩ := by
  rw [field,Set.indicator_of_mem hx]
  exact MomentFunctionalBasic.extension_on ξ (δ*Real.exp T) _ hx

theorem field_off (δ T : ℝ) (ξ : ℂ) (u : DirichletSpace.Space δ T ξ)
    {x : ℂ} (hx : x∉closedBall ξ (δ*Real.exp T)) : field δ T ξ u x=0 :=
  Set.indicator_of_notMem hx _

/-- Boundary continuity follows from the actual trace; no extension property is assumed. -/
theorem field_continuous (δ T : ℝ) (ξ : ℂ) (u : DirichletSpace.Space δ T ξ) :
    Continuous (field δ T ξ u) := by
  apply continuous_indicator
  · intro x hx
    have hs : x∈sphere ξ (δ*Real.exp T) := frontier_closedBall_subset_sphere hx
    have hc : x∈closedBall ξ (δ*Real.exp T) := sphere_subset_closedBall hs
    rw [MomentFunctionalBasic.extension_on ξ (δ*Real.exp T) _ hc]
    apply DirichletSpace.trace δ T ξ u ⟨x,hc⟩
    simpa only [mem_sphere,dist_eq_norm] using hs
  · exact (MomentFunctionalBasic.extension ξ (δ*Real.exp T) _).continuous.continuousOn

theorem field_bound (δ T : ℝ) (ξ : ℂ) (u : DirichletSpace.Space δ T ξ) (x : ℂ) :
    ‖field δ T ξ u x‖≤‖u‖ := by
  by_cases hx : x∈closedBall ξ (δ*Real.exp T)
  · rw [field_on δ T ξ u hx]
    exact (u : DirichletSpace.Ambient δ T ξ).norm_coe_le_norm ⟨x,hx⟩
  · rw [field_off δ T ξ u hx,norm_zero]
    exact norm_nonneg _

theorem field_support (δ T : ℝ) (ξ : ℂ) (u : DirichletSpace.Space δ T ξ) :
    Function.support (field δ T ξ u)⊆closedBall ξ (δ*Real.exp T) := by
  intro x hx
  by_contra H
  exact hx (field_off δ T ξ u H)

theorem field_tsupport (δ T : ℝ) (ξ : ℂ) (u : DirichletSpace.Space δ T ξ) :
    tsupport (field δ T ξ u)⊆closedBall ξ (δ*Real.exp T) :=
  closure_minimal (field_support δ T ξ u) isClosed_closedBall

theorem field_compactSupport (δ T : ℝ) (ξ : ℂ) (u : DirichletSpace.Space δ T ξ) :
    HasCompactSupport (field δ T ξ u) :=
  (isCompact_closedBall ξ (δ*Real.exp T)).of_isClosed_subset
    isClosed_closure (field_tsupport δ T ξ u)

/-- A source coordinate on any ambient domain, with the actual zero extension. -/
def coordinate (D : Domain) (δ T : ℝ) (ξ : ℂ) (u : DirichletSpace.Space δ T ξ) : Space D :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => field δ T ξ u x)
    ((field_continuous δ T ξ u).comp continuous_subtype_val) ‖u‖
    (fun x => field_bound δ T ξ u x)

@[simp] theorem coordinate_apply (D : Domain) (δ T : ℝ) (ξ : ℂ)
    (u : DirichletSpace.Space δ T ξ) (x : D.region) :
    coordinate D δ T ξ u x=field δ T ξ u x := rfl

theorem coordinate_bound (D : Domain) (δ T : ℝ) (ξ : ℂ)
    (u : DirichletSpace.Space δ T ξ) : ‖coordinate D δ T ξ u‖≤‖u‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg u)).mpr fun x => field_bound δ T ξ u x

/-- Linearity is proved separately inside and outside the physical disk. -/
def linear (D : Domain) (δ T : ℝ) (ξ : ℂ) : DirichletSpace.Space δ T ξ →ₗ[ℝ] Space D where
  toFun := coordinate D δ T ξ
  map_add' u v := by
    ext x
    change field δ T ξ (u+v) x=field δ T ξ u x+field δ T ξ v x
    by_cases hx : (x:ℂ)∈closedBall ξ (δ*Real.exp T)
    · rw [field_on δ T ξ (u+v) hx,field_on δ T ξ u hx,field_on δ T ξ v hx]
      rfl
    · rw [field_off δ T ξ (u+v) hx,field_off δ T ξ u hx,field_off δ T ξ v hx,add_zero]
  map_smul' c u := by
    ext x
    change field δ T ξ (c • u) x=c*field δ T ξ u x
    by_cases hx : (x:ℂ)∈closedBall ξ (δ*Real.exp T)
    · rw [field_on δ T ξ (c • u) hx,field_on δ T ξ u hx]
      rfl
    · rw [field_off δ T ξ (c • u) hx,field_off δ T ξ u hx,mul_zero]

/-- Continuous zero extension in the actual weighted-coordinate source space. -/
def operator (D : Domain) (δ T : ℝ) (ξ : ℂ) : DirichletSpace.Space δ T ξ →L[ℝ] Space D :=
  (linear D δ T ξ).mkContinuous 1 (by
    intro u
    change ‖coordinate D δ T ξ u‖≤1*‖u‖
    simpa only [one_mul] using coordinate_bound D δ T ξ u)

@[simp] theorem operator_apply (D : Domain) (δ T : ℝ) (ξ : ℂ)
    (u : DirichletSpace.Space δ T ξ) (x : D.region) :
    operator D δ T ξ u x=field δ T ξ u x := rfl

theorem operator_apply_on (D : Domain) (δ T : ℝ) (ξ : ℂ)
    (u : DirichletSpace.Space δ T ξ) (x : D.region)
    (hx : (x:ℂ)∈closedBall ξ (δ*Real.exp T)) :
    operator D δ T ξ u x=(u : DirichletSpace.Ambient δ T ξ) ⟨x,hx⟩ :=
  field_on δ T ξ u hx

theorem operator_apply_off (D : Domain) (δ T : ℝ) (ξ : ℂ)
    (u : DirichletSpace.Space δ T ξ) (x : D.region)
    (hx : (x:ℂ)∉closedBall ξ (δ*Real.exp T)) : operator D δ T ξ u x=0 :=
  field_off δ T ξ u hx

theorem operator_norm (D : Domain) (δ T : ℝ) (ξ : ℂ) :
    ‖operator D δ T ξ‖≤1 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

theorem operator_norm_eq (D : Domain) (δ T : ℝ) (ξ : ℂ)
    (hball : closedBall ξ (δ*Real.exp T)⊆D.region) (u : DirichletSpace.Space δ T ξ) :
    ‖operator D δ T ξ u‖=‖u‖ := by
  apply le_antisymm (coordinate_bound D δ T ξ u)
  change ‖(u : DirichletSpace.Ambient δ T ξ)‖≤_
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  have E := operator_apply_on D δ T ξ u ⟨x,hball x.property⟩ x.property
  rw [←E]
  exact (operator D δ T ξ u).norm_coe_le_norm _

theorem operator_injective (D : Domain) (δ T : ℝ) (ξ : ℂ)
    (hball : closedBall ξ (δ*Real.exp T)⊆D.region) :
    Function.Injective (operator D δ T ξ) := by
  intro u v h
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  have E := congrArg (fun F : Space D => F ⟨x,hball x.property⟩) h
  exact (operator_apply_on D δ T ξ u ⟨x,hball x.property⟩ x.property).symm.trans
    (E.trans (operator_apply_on D δ T ξ v ⟨x,hball x.property⟩ x.property))

end PDELibNextR18.ZeroExtension
