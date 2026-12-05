import PDELibNextR29.Bubble.SmoothBubbleBasis

/-!
# Genuine tails of the scale and translation Jacobi modes

Original private PDELib R31 proofs by OpenAI Codex (contributor decay_r31).
Every estimate is derived from the actual rational modes retained from R28,
not supplied as asymptotic data. The scale mode tends to one; only the two
translation modes decay to zero. This distinction matters for enlarged cutoff
energy and does not assert a full Jacobi kernel classification or inverse.
Preserve inherited PDELib, Mathlib and DifferentialGeometry author/license
notices. Personal research use only; no external publication or transmission.
-/
noncomputable section
namespace PDELibNextR31.JacobiDecay
open PDELibNextR28.BubbleMomentModes (jacobi)
open PDELibNextR29.SmoothBubbleBasis (jacobi_rational)

private theorem coordinate_tail {δ r x : ℝ} (hδ : 0<δ) (hr : 0<r)
    (hx : |x|≤r) : |2*δ*x/(δ^2+r^2)|≤2*δ/r := by
  have hd : 0<δ^2+r^2 := by positivity
  rw [abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos hδ,abs_of_pos hd]
  calc
    2*δ*|x|/(δ^2+r^2) ≤ 2*δ*r/(δ^2+r^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) hd.le
    _ ≤ 2*δ/r := by
      apply (div_le_div_iff₀ hd hr).mpr
      nlinarith [mul_nonneg (show 0≤2*δ by positivity) (sq_nonneg δ)]

/-- The actual first translation mode has the inverse-radius tail. -/
theorem translation_one_abs_le {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ)
    (hr : 0<‖z-ξ‖) : |jacobi δ ξ 1 z|≤2*δ/‖z-ξ‖ := by
  rw [jacobi_rational hδ]
  exact coordinate_tail hδ hr (Complex.abs_re_le_norm (z-ξ))

/-- The actual second translation mode has the same inverse-radius tail. -/
theorem translation_two_abs_le {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ)
    (hr : 0<‖z-ξ‖) : |jacobi δ ξ 2 z|≤2*δ/‖z-ξ‖ := by
  rw [jacobi_rational hδ]
  exact coordinate_tail hδ hr (Complex.abs_im_le_norm (z-ξ))

/-- Both genuine translation modes decay; the scale mode is explicitly excluded. -/
theorem translation_abs_le {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) (i : Fin 3)
    (hi : i≠0) (hr : 0<‖z-ξ‖) : |jacobi δ ξ i z|≤2*δ/‖z-ξ‖ := by
  fin_cases i
  · exact (hi rfl).elim
  · exact translation_one_abs_le hδ ξ z hr
  · exact translation_two_abs_le hδ ξ z hr

/-- Tail control uniformly in physical scale and centre on an enlarged annulus. -/
theorem translation_abs_le_of_radius {δ R : ℝ} (hδ : 0<δ) (hR : 0<R)
    (ξ z : ℂ) (i : Fin 3) (hi : i≠0) (hr : R*δ≤‖z-ξ‖) :
    |jacobi δ ξ i z|≤2/R := by
  have hz : 0<‖z-ξ‖ := lt_of_lt_of_le (mul_pos hR hδ) hr
  apply (translation_abs_le hδ ξ z i hi hz).trans
  apply (div_le_div_iff₀ hz hR).mpr
  nlinarith

/-- Exact nondecaying tail of the actual dilation mode. -/
theorem dilation_one_sub {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) :
    1-jacobi δ ξ 0 z=2*δ^2/(δ^2+‖z-ξ‖^2) := by
  rw [jacobi_rational hδ]
  simp only [Matrix.cons_val_zero]
  have hd : δ^2+‖z-ξ‖^2≠0 := by positivity
  field_simp
  ring

/-- The scale mode is bounded above by its nonzero far-field limit. -/
theorem dilation_le_one {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) :
    jacobi δ ξ 0 z≤1 := by
  have h := dilation_one_sub hδ ξ z
  have hn : 0≤2*δ^2/(δ^2+‖z-ξ‖^2) := by positivity
  linarith

/-- An exact positive defect from the far-field constant. -/
theorem dilation_remainder {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ) :
    |jacobi δ ξ 0 z-1|=2*δ^2/(δ^2+‖z-ξ‖^2) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (dilation_le_one hδ ξ z))]
  convert dilation_one_sub hδ ξ z using 1; ring

/-- The dilation mode approaches one at inverse-square radius rate. -/
theorem dilation_remainder_le {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ)
    (hr : 0<‖z-ξ‖) : |jacobi δ ξ 0 z-1|≤2*δ^2/‖z-ξ‖^2 := by
  rw [dilation_remainder hδ]
  apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hr)
  nlinarith [sq_nonneg δ]

/-- Uniform approach to one outside the enlarged physical inner radius. -/
theorem dilation_remainder_le_of_radius {δ R : ℝ} (hδ : 0<δ) (hR : 0<R)
    (ξ z : ℂ) (hr : R*δ≤‖z-ξ‖) : |jacobi δ ξ 0 z-1|≤2/R^2 := by
  have hz : 0<‖z-ξ‖ := lt_of_lt_of_le (mul_pos hR hδ) hr
  apply (dilation_remainder_le hδ ξ z hz).trans
  apply (div_le_div_iff₀ (sq_pos_of_pos hz) (sq_pos_of_pos hR)).mpr
  have hsq := mul_self_le_mul_self (mul_nonneg hR.le hδ.le) hr
  nlinarith

/-- The genuine scale mode is uniformly separated from zero beyond twice its scale. -/
theorem dilation_ge_half {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ)
    (hr : 2*δ≤‖z-ξ‖) : (1/2:ℝ)≤jacobi δ ξ 0 z := by
  rw [jacobi_rational hδ]
  simp only [Matrix.cons_val_zero]
  have hd : 0<δ^2+‖z-ξ‖^2 := by positivity
  apply (le_div_iff₀ hd).mpr
  have hsq := mul_self_le_mul_self (show 0≤2*δ by positivity) hr
  nlinarith [sq_nonneg δ]

/-- This pointwise lower bound prevents treating the dilation tail as decaying. -/
theorem dilation_sq_ge_quarter {δ : ℝ} (hδ : 0<δ) (ξ z : ℂ)
    (hr : 2*δ≤‖z-ξ‖) : (1/4:ℝ)≤(jacobi δ ξ 0 z)^2 := by
  have h := dilation_ge_half hδ ξ z hr
  nlinarith [sq_nonneg (jacobi δ ξ 0 z-1/2)]

end PDELibNextR31.JacobiDecay
