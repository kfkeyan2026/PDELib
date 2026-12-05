module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

/-! # Strict contact by shrinking an exterior ball in a real inner product space -/
@[expose] public noncomputable section
open Metric Set InnerProductSpace
namespace PDELib.Elliptic.DomainPerron

/-- Halving the original exterior ball toward its boundary contact makes the
contact strict on the complement away from the selected point. -/
theorem strict_exterior_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {c p : E} {r : ℝ} (hr : 0 < r) (hdis : Disjoint (ball c r) Ω) (ht : ‖p-c‖ = r) :
    ∃ d : E, ‖p-d‖ = r/2 ∧ (∀ x ∈ closure Ω, r/2 ≤ ‖x-d‖) ∧
      ∀ x ∈ closure Ω, x ≠ p → r/2 < ‖x-d‖ := by
  have hsep : closure Ω ⊆ {z | r ≤ ‖z-c‖} := by
    refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    change r ≤ ‖z-c‖
    by_contra! h
    exact Set.disjoint_left.mp hdis (mem_ball_iff_norm.mpr h) hz
  let d := (1/2:ℝ) • (c+p)
  have hmid (x : E) : 4*‖x-d‖^2 + r^2 = 2*‖x-c‖^2 + 2*‖x-p‖^2 := by
    have hs : (x-c)+(x-p) = (2:ℝ) • (x-d) := by dsimp [d]; module
    have hv : (x-c)-(x-p) = p-c := by abel
    have he := parallelogram_law_with_norm ℝ (x-c) (x-p)
    rw [hs,hv,norm_smul,ht] at he
    norm_num at he
    linarith
  refine ⟨d,?_,?_,?_⟩
  · have hp : p-d = (1/2:ℝ) • (p-c) := by dsimp [d]; module
    rw [hp,norm_smul,ht]
    norm_num [div_eq_mul_inv,mul_comm]
  · intro x hx
    apply (sq_le_sq₀ (half_pos hr).le (norm_nonneg _)).mp
    have := (sq_le_sq₀ hr.le (norm_nonneg _)).mpr (hsep hx)
    nlinarith [hmid x,sq_nonneg ‖x-p‖]
  · intro x hx hne
    apply (sq_lt_sq₀ (half_pos hr).le (norm_nonneg _)).mp
    have := (sq_le_sq₀ hr.le (norm_nonneg _)).mpr (hsep hx)
    nlinarith [hmid x,sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]

end PDELib.Elliptic.DomainPerron
