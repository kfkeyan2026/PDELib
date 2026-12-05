module

/- Extracted from the migrated LE1010/CoerciveFormComplete.lean.
Original author rights retained; see inventory/sources.tsv. -/
public import PDELib.Operators.InverseSelfAdjoint

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section
namespace PDELib.Variational
open Set Filter
open scoped Topology RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A closed form is represented on its complete energy-norm Hilbert space.
The diagonal equality is the manuscript's definition of the energy norm.
No solver, operator, inverse identity, or self-adjointness is supplied.
闭形式在完整的能量范数 Hilbert 空间上表述；对角等式正是正文中的范数定义。 -/
structure ClosedFormData where
  embed : V →L[ℝ] H
  form : V →L[ℝ] V →L[ℝ] ℝ
  embed_injective : Function.Injective embed
  embed_dense : DenseRange embed
  form_symmetric : ∀ u v, form u v = form v u
  energy_norm : ∀ u, form u u = ‖u‖ ^ 2
  lower_bound : ∀ u, ‖embed u‖ ^ 2 ≤ form u u

variable (D : ClosedFormData (H := H) (V := V))

namespace ClosedFormData

omit [CompleteSpace H] [CompleteSpace V] in
theorem form_eq_inner (u v : V) : D.form u v = inner ℝ u v := by
  have hd := D.energy_norm (u + v)
  have he : D.form (u + v) (u + v) =
      D.form u u + D.form u v + D.form v u + D.form v v := by
    simp only [map_add, add_apply]
    ring
  rw [he, D.energy_norm, D.energy_norm, D.form_symmetric v u, norm_add_sq_real] at hd
  linarith

omit [CompleteSpace H] [CompleteSpace V] in
theorem embed_norm_le (u : V) : ‖D.embed u‖ ≤ ‖u‖ := by
  have hh := D.lower_bound u
  rw [D.energy_norm] at hh
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

/-- The weak solver is the actual Riesz adjoint of the inclusion. -/
def solve : H →L[ℝ] V := D.embed.adjoint

def green : H →L[ℝ] H := D.embed.comp D.solve

def SolvesWeak (u : V) (F : H) : Prop :=
  ∀ h : V, D.form u h = inner ℝ F (D.embed h)

theorem solve_weak (F : H) : D.SolvesWeak (D.solve F) F := by
  intro h
  rw [D.form_eq_inner]
  exact ContinuousLinearMap.adjoint_inner_left D.embed h F

theorem solve_unique (F : H) (u : V) (hu : D.SolvesWeak u F) : u = D.solve F := by
  apply ext_inner_right ℝ
  intro h
  rw [← D.form_eq_inner]
  exact (hu h).trans ((D.solve_weak F h).symm.trans (D.form_eq_inner _ _))

theorem exists_unique_weak (F : H) : ∃! u : V, D.SolvesWeak u F :=
  ⟨D.solve F, D.solve_weak F, fun u hu => D.solve_unique F u hu⟩

theorem green_norm_le_one : ‖D.green‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro F
  have hl := D.lower_bound (D.solve F)
  rw [D.solve_weak F (D.solve F)] at hl
  have hc := real_inner_le_norm F (D.embed (D.solve F))
  change ‖D.green F‖ ≤ 1 * ‖F‖
  change ‖D.green F‖ ^ 2 ≤ inner ℝ F (D.green F) at hl
  change inner ℝ F (D.green F) ≤ ‖F‖ * ‖D.green F‖ at hc
  nlinarith [norm_nonneg F, norm_nonneg (D.green F)]

theorem green_nonnegative (F : H) : 0 ≤ inner ℝ F (D.green F) := by
  have hs := D.solve_weak F (D.solve F)
  rw [D.energy_norm] at hs
  change 0 ≤ inner ℝ F (D.embed (D.solve F))
  rw [← hs]
  positivity

theorem green_selfAdjoint : IsSelfAdjoint D.green := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro F F₀
  have hs := D.form_symmetric (D.solve F) (D.solve F₀)
  rw [D.solve_weak F (D.solve F₀), D.solve_weak F₀ (D.solve F)] at hs
  change inner ℝ (D.embed (D.solve F)) F₀ = inner ℝ F (D.embed (D.solve F₀))
  exact (real_inner_comm _ _).trans hs.symm

theorem green_injective : Function.Injective D.green := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro F hF
  have hu : D.solve F = 0 := D.embed_injective (hF.trans (map_zero D.embed).symm)
  have hpair : ∀ h : V, inner ℝ F (D.embed h) = 0 := by
    intro h
    have hs := D.solve_weak F h
    rw [hu, map_zero, zero_apply] at hs
    exact hs.symm
  apply ext_inner_right ℝ
  intro x
  have hp : inner ℝ F x = 0 := D.embed_dense.induction_on x
    (isClosed_eq (by fun_prop) continuous_const) hpair
  simpa using hp

theorem green_dense : Dense (D.green.range : Set H) :=
  PDELib.Operators.InverseSelfAdjoint.dense_range_of_selfAdjoint_injective D.green
    D.green_selfAdjoint D.green_injective

/-- The native unbounded inverse is constructed from the reversed graph. -/
def associatedOperator : H →ₗ.[ℝ] H :=
  ((D.green.toLinearMap.graph).map (LinearEquiv.prodComm ℝ H H).toLinearMap).toLinearPMap

theorem associatedOperator_graph_iff (u F : H) :
    (u, F) ∈ D.associatedOperator.graph ↔ u = D.green F := by
  have hz : ∀ x : H × H,
      x ∈ (D.green.toLinearMap.graph).map (LinearEquiv.prodComm ℝ H H).toLinearMap →
        x.1 = 0 → x.2 = 0 := by
    intro x hx hx0
    rcases hx with ⟨z, hz, hxz⟩
    have hG : D.green z.1 = z.2 := ((LinearMap.mem_graph_iff D.green.toLinearMap z).mp hz).symm
    have hzero : z.2 = 0 := by simpa only [LinearEquiv.coe_coe,
      LinearEquiv.prodComm_apply, Prod.swap, Prod.mk.injEq] using congrArg Prod.fst hxz |>.trans hx0
    have hF : z.1 = 0 := D.green_injective (hG.trans (hzero.trans (map_zero D.green).symm))
    have hx1 : z.1 = x.2 := by simpa using congrArg Prod.snd hxz
    exact hx1.symm.trans hF
  rw [associatedOperator, Submodule.toLinearPMap_graph_eq _ hz]
  simp only [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap,
    LinearEquiv.symm_prodComm, LinearEquiv.coe_coe, LinearEquiv.prodComm_apply,
    Prod.swap_prod_mk, LinearMap.mem_graph_iff, ContinuousLinearMap.coe_coe]

theorem associatedOperator_domain (u : H) :
    u ∈ D.associatedOperator.domain ↔
      ∃ v : V, D.embed v = u ∧ ∃ F : H, D.SolvesWeak v F := by
  rw [LinearPMap.mem_domain_iff]
  simp only [D.associatedOperator_graph_iff]
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨D.solve F, rfl, F, D.solve_weak F⟩
  · rintro ⟨v, hv, F, hF⟩
    exact ⟨F, hv.symm.trans (congrArg D.embed (D.solve_unique F v hF))⟩

theorem associatedOperator_dense_selfAdjoint :
    Dense (D.associatedOperator.domain : Set H) ∧ IsSelfAdjoint D.associatedOperator :=
  PDELib.Operators.InverseSelfAdjoint.inverse_graph_dense_selfAdjoint D.associatedOperator D.green
    D.green_selfAdjoint D.green_injective D.associatedOperator_graph_iff

theorem associatedOperator_lower_bound (u : D.associatedOperator.domain) :
    ‖(u : H)‖ ^ 2 ≤ inner ℝ (D.associatedOperator u) (u : H) := by
  have hg := (D.associatedOperator_graph_iff _ _).mp (LinearPMap.mem_graph _ u)
  rw [hg]
  exact D.lower_bound (D.solve (D.associatedOperator u)) |>.trans_eq
    (D.solve_weak _ _)

/-- Complete abstract statement of the closed-form inverse lemma. -/
theorem coercive_form_inverse_complete :
    (∀ F : H, ∃! u : V, D.SolvesWeak u F) ∧
      ‖D.green‖ ≤ 1 ∧ Function.Injective D.green ∧
      (∀ F : H, 0 ≤ inner ℝ F (D.green F)) ∧ IsSelfAdjoint D.green ∧
      Dense (D.green.range : Set H) ∧
      (∀ u : H, u ∈ D.associatedOperator.domain ↔
        ∃ v : V, D.embed v = u ∧ ∃ F : H, D.SolvesWeak v F) ∧
      Dense (D.associatedOperator.domain : Set H) ∧ IsSelfAdjoint D.associatedOperator ∧
      (∀ u : D.associatedOperator.domain,
        ‖(u : H)‖ ^ 2 ≤ inner ℝ (D.associatedOperator u) (u : H)) :=
  ⟨D.exists_unique_weak, D.green_norm_le_one, D.green_injective, D.green_nonnegative,
    D.green_selfAdjoint, D.green_dense, D.associatedOperator_domain,
    D.associatedOperator_dense_selfAdjoint.1, D.associatedOperator_dense_selfAdjoint.2,
    D.associatedOperator_lower_bound⟩

end ClosedFormData
end PDELib.Variational
