import PDELibNextR9.Bubble.OrthogonalInverse

/-!
# Quantitative endpoint control of the actual solution-constraint Gram

Original private PDELib proofs, 2026. R7/R8/R9 provide the attributed actual
translation Green construction and cutoff. Exact dependence on the outer
endpoint proves a fixed positive lower bound for the magnitude of the response
Gram, without an invertibility or nonzero-denominator hypothesis. This does not
by itself establish an endpoint-uniform norm for the complete inverse.
-/
noncomputable section
open Set Real MeasureTheory
namespace PDELibNextR10.OrthogonalBounds
open PDELibBubble.Jacobi (prim)
open PDELibNextR7.TranslationGreen
open PDELibNextR7.TranslationCutoff (source source_continuous gram gram_pos)
open PDELibNextR9.OrthogonalKernel
open PDELibNextR9.OrthogonalInverse (pairing_sub)

private theorem h_source_interval {T : ℝ} (hT : 1≤T) :
    prim (-1) (h*source) T=prim (-1) (h*source) 1 := by
  have Z : prim 1 (h*source) T=0 := by
    unfold prim
    calc
      _ = ∫ _ in (1:ℝ)..T, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hT] at ht
        simp [PDELibNextR7.TranslationCutoff.source_zero
          (ht.1.trans (le_abs_self t))]
      _ = 0 := by simp
  have H := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((ch.mul source_continuous).intervalIntegrable (-1) 1)
    ((ch.mul source_continuous).intervalIntegrable 1 T)
  change prim (-1) (h*source) 1+prim 1 (h*source) T=prim (-1) (h*source) T at H
  rw [Z,add_zero] at H
  exact H.symm

theorem trace_quotient {T : ℝ} (hT : 1≤T) :
    green (-1) source T/w T=ratio T*gram-prim (-1) (h*source) 1 := by
  unfold green
  rw [PDELibNextR7.TranslationCutoff.gram_interval (by norm_num) hT,h_source_interval hT]
  unfold ratio
  field_simp [(w_pos T).ne']

/-- The only endpoint dependence is an explicitly known regular homogeneous mode. -/
theorem response_difference {S T : ℝ} (hS : 1≤S) (hT : 1≤T) (t : ℝ) :
    response T t=response S t-(ratio T-ratio S)*gram*w t := by
  unfold response PDELibNextR7.TranslationGreen.inverse
  rw [trace_quotient hT,trace_quotient hS]
  ring

theorem pairing_w : pairing w=gram := by
  unfold pairing gram prim
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Pi.mul_apply,mul_comm]

/-- Exact quadratic response-Gram variation, rather than qualitative negativity. -/
theorem responseGram_difference {S T : ℝ} (hS : 1≤S) (hT : 1≤T) :
    responseGram T=responseGram S-(ratio T-ratio S)*gram^2 := by
  have E : response T=fun t => response S t-((ratio T-ratio S)*gram)*w t :=
    funext fun t => response_difference hS hT t
  unfold responseGram
  rw [E,pairing_sub (response_continuous S) cw,pairing_w]
  ring

theorem responseGram_antitone : AntitoneOn responseGram (Ici (1:ℝ)) := by
  intro S hS T hT hST
  rw [responseGram_difference hS hT]
  have H : 0≤ratio T-ratio S := sub_nonneg.mpr (ratio_strictMono.monotone hST)
  nlinarith [mul_nonneg H (sq_nonneg gram)]

theorem responseGram_strictAnti : StrictAntiOn responseGram (Ici (1:ℝ)) := by
  intro S hS T hT hST
  rw [responseGram_difference hS hT]
  have H : 0<ratio T-ratio S := sub_pos.mpr (ratio_strictMono hST)
  nlinarith [mul_pos H (sq_pos_of_pos gram_pos)]

/-- A concrete fixed denominator bound; it is defined by a proved negative
response at outer endpoint 1, not an assumed coercivity constant. -/
def gap : ℝ := -responseGram 1

theorem gap_pos : 0<gap := neg_pos.mpr (responseGram_neg (by norm_num))

theorem gram_abs_lower {T : ℝ} (hT : 1≤T) : gap≤|responseGram T| := by
  rw [abs_of_neg (responseGram_neg hT)]
  have H := responseGram_antitone (show (1:ℝ)∈Ici 1 by simp) hT hT
  exact neg_le_neg H

theorem reciprocal_gram_bound {T : ℝ} (hT : 1≤T) :
    |1/responseGram T|≤1/gap := by
  rw [abs_div,abs_one]
  exact one_div_le_one_div_of_le gap_pos (gram_abs_lower hT)

/-- The actual coefficient has a denominator uniformly separated from zero.
The solution-moment numerator remains explicit; no full inverse bound is claimed. -/
theorem coefficient_bound {T : ℝ} (hT : 1≤T) (g : ℝ → ℝ) :
    |PDELibNextR9.OrthogonalInverse.coefficient T g|≤
      |pairing (PDELibNextR8.TranslationHalfLine.inverse T g)|/gap := by
  unfold PDELibNextR9.OrthogonalInverse.coefficient
  rw [abs_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) gap_pos (gram_abs_lower hT)

end PDELibNextR10.OrthogonalBounds
