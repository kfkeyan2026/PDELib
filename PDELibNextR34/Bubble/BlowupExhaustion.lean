import PDELibNextR34.Bubble.WeakRescaling
import PDELibNextR34.Bubble.WeakLimit

/-!
# Actual domains exhaust the plane after shrinking interior blow-up

Original private PDELib R34 proof by OpenAI Codex /root, 2026.
The centre may move arbitrarily, subject to a fixed positive interior ball.
Compact-support exhaustion is derived from the physical geometry and shrinking
positive scale. Inherited PDELib and Mathlib authorship is retained.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PDELibNextR34.BlowupExhaustion
open WeakRescaling WeakLimit

theorem exhausts {δ : ℕ → ℝ} {ξ : ℕ → ℂ} {Ω : ℕ → Set ℂ} {r : ℝ}
    (hδ : ∀ n, 0 < δ n) (hr : 0 < r)
    (ht : Tendsto δ atTop (𝓝 0)) (hball : ∀ n, ball (ξ n) r ⊆ Ω n) :
    Exhausts (fun n => (affine (δ n) (ξ n)) ⁻¹' Ω n) := by
  intro K hK
  obtain ⟨R,hR,hKR⟩ := hK.isBounded.subset_closedBall_lt 0 0
  have he : ∀ᶠ n in atTop, δ n*R < r :=
    (ht.mul_const R).eventually (gt_mem_nhds (by simpa using hr))
  filter_upwards [he] with n hn
  intro y hy
  apply hball n
  rw [mem_ball,dist_eq_norm]
  have hyR : ‖y‖ ≤ R := by simpa using hKR hy
  simpa [affine,norm_smul,Real.norm_eq_abs,abs_of_pos (hδ n)] using
    (mul_le_mul_of_nonneg_left hyR (hδ n).le).trans_lt hn

end PDELibNextR34.BlowupExhaustion
