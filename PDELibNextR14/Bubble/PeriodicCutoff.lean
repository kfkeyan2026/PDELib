import PDELibNextR13.Bubble.AngularPhysical
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A constructed compact angular partition and its derivative cancellations

Original private PDELib R14 proofs by OpenAI Codex, 2026. The two translates of
this actual smooth cutoff sum to one on the principal angular period. The first
and second derivative sums are proved from that identity, not assumed.
Mathlib smoothTransition and inherited PDELib authorship are acknowledged.
For the commissioning researcher's private use; no publication grant is added.
-/
noncomputable section
open Set Real MeasureTheory
namespace PDELibNextR14.PeriodicCutoff

/-- An explicit smooth cutoff supported in two angular periods. -/
def cutoff (θ : ℝ) : ℝ :=
  Real.smoothTransition ((θ+Real.pi)/(2*Real.pi)) -
  Real.smoothTransition ((θ-Real.pi)/(2*Real.pi))

theorem cutoff_contDiff : ContDiff ℝ 2 cutoff := by
  unfold cutoff
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem cutoff_zero_left {θ : ℝ} (h : θ ≤ -Real.pi) : cutoff θ=0 := by
  unfold cutoff
  rw [Real.smoothTransition.zero_of_nonpos (by apply div_nonpos_of_nonpos_of_nonneg <;> linarith [Real.pi_pos]),
    Real.smoothTransition.zero_of_nonpos (by apply div_nonpos_of_nonpos_of_nonneg <;> linarith [Real.pi_pos])]
  ring

theorem cutoff_zero_right {θ : ℝ} (h : 3*Real.pi ≤ θ) : cutoff θ=0 := by
  unfold cutoff
  rw [Real.smoothTransition.one_of_one_le (by apply (le_div_iff₀ (by positivity : 0<2*Real.pi)).2;linarith [Real.pi_pos]),
    Real.smoothTransition.one_of_one_le (by apply (le_div_iff₀ (by positivity : 0<2*Real.pi)).2;linarith)]
  ring

theorem cutoff_support : tsupport cutoff ⊆ Icc (-Real.pi) (3*Real.pi) := by
  apply closure_minimal _ isClosed_Icc
  intro θ hθ
  by_contra h
  have hz : cutoff θ=0 := by
    rcases not_and_or.mp h with h|h
    · exact cutoff_zero_left (le_of_not_ge h)
    · exact cutoff_zero_right (le_of_not_ge h)
  exact hθ hz

theorem cutoff_compact : HasCompactSupport cutoff :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport cutoff) cutoff_support

/-- Exact two-translate partition, including both endpoints. -/
theorem cutoff_partition {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    cutoff θ + cutoff (θ+2*Real.pi)=1 := by
  unfold cutoff
  have A : (θ+2*Real.pi-Real.pi)/(2*Real.pi)=(θ+Real.pi)/(2*Real.pi) := by ring
  have B : Real.smoothTransition ((θ-Real.pi)/(2*Real.pi))=0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [hθ.2]) (by positivity))
  have C : Real.smoothTransition ((θ+2*Real.pi+Real.pi)/(2*Real.pi))=1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity : 0<2*Real.pi)).2 (by linarith [hθ.1]))
  rw [A,B,C]
  ring

/-- The first derivative of the actual two-translate sum. -/
theorem cutoff_sum_deriv (θ : ℝ) :
    deriv (fun x => cutoff x+cutoff (x+2*Real.pi)) θ=
      deriv cutoff θ+deriv cutoff (θ+2*Real.pi) := by
  have hd := cutoff_contDiff.differentiable (by norm_num)
  convert (((hd θ).hasDerivAt).add
    (((hd (θ+2*Real.pi)).hasDerivAt).comp θ ((hasDerivAt_id θ).add_const _))).deriv using 1 <;> first | rfl | simp only [mul_one]

/-- Genuine cancellation of the first cutoff derivative on one period. -/
theorem cutoff_first_partition {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    deriv cutoff θ+deriv cutoff (θ+2*Real.pi)=0 := by
  have H : EqOn (fun x => cutoff x+cutoff (x+2*Real.pi)) (fun _ => (1:ℝ))
      (Ioo (-Real.pi) Real.pi) := fun x hx => cutoff_partition ⟨hx.1.le,hx.2.le⟩
  have hh := H.deriv isOpen_Ioo hθ
  simpa only [cutoff_sum_deriv,deriv_const] using hh

theorem cutoff_second_partition {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    deriv (deriv cutoff) θ+deriv (deriv cutoff) (θ+2*Real.pi)=0 := by
  have H : EqOn (fun x => deriv cutoff x+deriv cutoff (x+2*Real.pi)) (fun _ => (0:ℝ))
      (Ioo (-Real.pi) Real.pi) := fun _ hx => cutoff_first_partition hx
  have hd := cutoff_contDiff.differentiable_deriv_two
  have E : deriv (fun x => deriv cutoff x+deriv cutoff (x+2*Real.pi)) θ=
      deriv (deriv cutoff) θ+deriv (deriv cutoff) (θ+2*Real.pi) := by
    convert (((hd θ).hasDerivAt).add
      (((hd (θ+2*Real.pi)).hasDerivAt).comp θ ((hasDerivAt_id θ).add_const _))).deriv using 1 <;> first | rfl | simp only [mul_one]
  have hh := H.deriv isOpen_Ioo hθ
  simpa only [E,deriv_const] using hh

theorem cutoff_first_support : tsupport (deriv cutoff) ⊆ Icc (-Real.pi) (3*Real.pi) :=
  (tsupport_deriv_subset).trans cutoff_support

theorem cutoff_second_support : tsupport (deriv (deriv cutoff)) ⊆ Icc (-Real.pi) (3*Real.pi) :=
  (tsupport_deriv_subset).trans cutoff_first_support


theorem cutoff_first_continuous : Continuous (deriv cutoff) :=
  cutoff_contDiff.continuous_deriv (by norm_num)

theorem cutoff_second_continuous : Continuous (deriv (deriv cutoff)) :=
  ((contDiff_succ_iff_deriv (n:=1)).mp cutoff_contDiff).2.2.continuous_deriv (by norm_num)

theorem cutoff_first_partition_closed {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    deriv cutoff θ+deriv cutoff (θ+2*Real.pi)=0 := by
  have H : EqOn (fun x => deriv cutoff x+deriv cutoff (x+2*Real.pi)) (fun _ => (0:ℝ))
      (Ioo (-Real.pi) Real.pi) := fun _ hx => cutoff_first_partition hx
  have hh := H.closure (cutoff_first_continuous.add
    (cutoff_first_continuous.comp (continuous_id.add continuous_const))) continuous_const
  rw [closure_Ioo (by linarith [Real.pi_pos] : -Real.pi ≠ Real.pi)] at hh
  exact hh hθ

theorem cutoff_second_partition_closed {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    deriv (deriv cutoff) θ+deriv (deriv cutoff) (θ+2*Real.pi)=0 := by
  have H : EqOn (fun x => deriv (deriv cutoff) x+deriv (deriv cutoff) (x+2*Real.pi))
      (fun _ => (0:ℝ)) (Ioo (-Real.pi) Real.pi) := fun _ hx => cutoff_second_partition hx
  have hh := H.closure (cutoff_second_continuous.add
    (cutoff_second_continuous.comp (continuous_id.add continuous_const))) continuous_const
  rw [closure_Ioo (by linarith [Real.pi_pos] : -Real.pi ≠ Real.pi)] at hh
  exact hh hθ

end PDELibNextR14.PeriodicCutoff
