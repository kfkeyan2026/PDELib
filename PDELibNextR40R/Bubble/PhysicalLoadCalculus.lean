import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# The positive physical load and its logarithmic coordinate

Original private PDELib R40R proofs by OpenAI Codex (contributor physical_load_calculus).
Uses the pinned Mathlib real logarithm/exponential order and derivative APIs.
The physical load is positive; no statement at zero or negative loads is made.
This file supplies exact coordinate changes, not reduced zero existence,
Robin asymptotics, or regularity in the concentration scale or centre.
All inherited author and license notices are retained. Personal research only.
-/

noncomputable section

namespace PDELibNextR40R.PhysicalLoadCalculus

/-- Logarithmic detuning of a positive physical load from its matching load. -/
def logLoad (l₀ l : ℝ) : ℝ := Real.log (l / l₀)

/-- Returning to the physical load recovers the given positive value exactly. -/
theorem load_logLoad {l₀ l : ℝ} (hl₀ : 0 < l₀) (hl : 0 < l) :
    l₀ * Real.exp (logLoad l₀ l) = l := by
  rw [logLoad, Real.exp_log (div_pos hl hl₀)]
  field_simp [hl₀.ne']

/-- The logarithmic coordinate recovers every real detuning. -/
theorem logLoad_load {l₀ : ℝ} (hl₀ : 0 < l₀) (σ : ℝ) :
    logLoad l₀ (l₀ * Real.exp σ) = σ := by
  rw [logLoad]
  rw [mul_div_cancel_left₀ _ hl₀.ne', Real.log_exp]

/-- The open detuning interval is precisely a positive multiplicative load band. -/
theorem abs_logLoad_lt_iff {l₀ l : ℝ} (hl₀ : 0 < l₀) (hl : 0 < l) (s : ℝ) :
    |logLoad l₀ l| < s ↔ l₀ * Real.exp (-s) < l ∧ l < l₀ * Real.exp s := by
  rw [abs_lt, logLoad, Real.lt_log_iff_exp_lt (div_pos hl hl₀),
    Real.log_lt_iff_lt_exp (div_pos hl hl₀), lt_div_iff₀ hl₀, div_lt_iff₀ hl₀]
  simp only [mul_comm]

/-- The closed detuning interval is precisely the closed multiplicative band. -/
theorem abs_logLoad_le_iff {l₀ l : ℝ} (hl₀ : 0 < l₀) (hl : 0 < l) (s : ℝ) :
    |logLoad l₀ l| ≤ s ↔ l₀ * Real.exp (-s) ≤ l ∧ l ≤ l₀ * Real.exp s := by
  rw [abs_le, logLoad, Real.le_log_iff_exp_le (div_pos hl hl₀),
    Real.log_le_iff_le_exp (div_pos hl hl₀), le_div_iff₀ hl₀, div_le_iff₀ hl₀]
  simp only [mul_comm]

/-- The physical-load derivative is the reciprocal load, not one. -/
theorem hasDerivAt_logLoad {l₀ l : ℝ} (hl₀ : 0 < l₀) (hl : 0 < l) :
    HasDerivAt (logLoad l₀) (1 / l) l := by
  have H : HasDerivAt (fun t : ℝ => Real.log (t / l₀)) ((1 / l₀) / (l / l₀)) l :=
    ((hasDerivAt_id l).div_const l₀).log (div_ne_zero hl.ne' hl₀.ne')
  have he : (1 / l₀) / (l / l₀) = 1 / l := by field_simp [hl₀.ne', hl.ne']
  rw [he] at H
  exact H

/-- A derivative of the genuine logarithmic-load family yields its derivative
with respect to the positive physical load, with the exact reciprocal factor. -/
theorem hasDerivAt_reparam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l₀ l : ℝ} (hl₀ : 0 < l₀) (hl : 0 < l)
    {f : ℝ → E} {v : E} (hf : HasDerivAt f v (logLoad l₀ l)) :
    HasDerivAt (fun t => f (logLoad l₀ t)) ((1 / l) • v) l := by
  exact hf.scomp l (hasDerivAt_logLoad hl₀ hl)

end PDELibNextR40R.PhysicalLoadCalculus
