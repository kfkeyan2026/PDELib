import PDELibNextR8.Bubble.TranslationHalfLine
import PDELibNextR7.Bubble.TranslationCutoff
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A nonzero response Gram denominator for solution-space orthogonality

Original private PDELib proofs, 2026. The actual resonant Green inverse and
compact cutoff are inherited from R7/R8 with their recorded authorship. The
Wronskian yields a strictly increasing fundamental-solution quotient, hence a
negative regular Dirichlet Green response to the positive cutoff source. This
proves the denominator needed to impose a constraint on the SOLUTION, not on
its source. No general-domain inverse is assumed or asserted.
-/
noncomputable section
open Set Real MeasureTheory
namespace PDELibNextR9.OrthogonalKernel
open PDELibBubble.Jacobi (prim p)
open PDELibNextR7.TranslationGreen
open PDELibNextR7.TranslationCutoff (source source_continuous cutoff cutoff_nonneg)

def ratio (t : ℝ) := h t/w t

theorem ratio_deriv (t : ℝ) : HasDerivAt ratio (1/(w t)^2) t := by
  convert (h_deriv t).div (w_deriv t) (w_pos t).ne' using 1
  · rfl
  · have H := wronskian t
    congr 1
    nlinarith

theorem ratio_strictMono : StrictMono ratio :=
  strictMono_of_hasDerivAt_pos ratio_deriv (fun t => by have H := w_pos t; positivity)

def outerMode (T t : ℝ) := h t-ratio T*w t

theorem outerMode_nonpos {T t : ℝ} (ht : t≤T) : outerMode T t≤0 := by
  have H := ratio_strictMono.monotone ht
  unfold ratio at H
  have E : h t=(h t/w t)*w t := by field_simp [(w_pos t).ne']
  unfold outerMode ratio
  rw [E]
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right H (w_pos t).le)

theorem outerMode_neg {T t : ℝ} (ht : t<T) : outerMode T t<0 := by
  have H := ratio_strictMono ht
  unfold ratio at H
  have E : h t=(h t/w t)*w t := by field_simp [(w_pos t).ne']
  unfold outerMode ratio
  rw [E]
  exact sub_neg.mpr (mul_lt_mul_of_pos_right H (w_pos t))

theorem outerMode_continuous (T : ℝ) : Continuous (outerMode T) :=
  ch.sub (continuous_const.mul cw)

/-- The split expression displays the sign of the actual Green kernel. -/
theorem inverse_split (L T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    PDELibNextR7.TranslationGreen.inverse L T g t=
      outerMode T t*prim L (w*g) t+w t*prim t ((outerMode T)*g) T := by
  have A := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((cw.mul hg).intervalIntegrable L t) ((cw.mul hg).intervalIntegrable t T)
  have B := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((ch.mul hg).intervalIntegrable L t) ((ch.mul hg).intervalIntegrable t T)
  change prim L (w*g) t+prim t (w*g) T=prim L (w*g) T at A
  change prim L (h*g) t+prim t (h*g) T=prim L (h*g) T at B
  have C : prim t ((outerMode T)*g) T=prim t (h*g) T-ratio T*prim t (w*g) T := by
    unfold prim
    have E : ((outerMode T)*g)=(h*g)-fun s => ratio T*(w*g) s := by
      funext s;simp [outerMode];ring
    rw [E]
    simp only [Pi.sub_apply]
    have I : IntervalIntegrable (fun s => ratio T*(w*g) s) volume t T :=
      (continuous_const.mul (cw.mul hg)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub ((ch.mul hg).intervalIntegrable _ _) I,
      intervalIntegral.integral_const_mul]
  rw [C]
  unfold PDELibNextR7.TranslationGreen.inverse green outerMode ratio
  rw [←A,←B]
  field_simp [(w_pos T).ne']
  ring

/-- The fixed regular response to the actual cutoff source. -/
def response (T : ℝ) := PDELibNextR7.TranslationGreen.inverse (-1) T source

theorem response_continuous (T : ℝ) : Continuous (response T) :=
  continuous_iff_continuousAt.mpr fun t =>
    (inverse_deriv (-1) T t source_continuous).continuousAt

theorem source_nonneg (t : ℝ) : 0≤source t :=
  mul_nonneg (w_pos t).le (cutoff_nonneg t)

@[simp] theorem source_zero_value : source 0=1 := by
  norm_num [source,cutoff,w,PDELibBubble.Jacobi.z]

theorem response_nonpos {T t : ℝ} (htL : -1≤t) (htT : t≤T) : response T t≤0 := by
  rw [response,inverse_split (-1) T t source_continuous]
  have A : 0≤prim (-1) (w*source) t :=
    intervalIntegral.integral_nonneg_of_forall htL (fun s => mul_nonneg (w_pos s).le (source_nonneg s))
  have B : prim t ((outerMode T)*source) T≤0 := by
    have H := intervalIntegral.integral_mono_on (μ:=volume) htT
      (((outerMode_continuous T).mul source_continuous).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable t T) (fun s hs =>
        mul_nonpos_of_nonpos_of_nonneg (outerMode_nonpos hs.2) (source_nonneg s))
    simpa [prim] using H
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (outerMode_nonpos htT) A)
    (mul_nonpos_of_nonneg_of_nonpos (w_pos t).le B)

theorem response_zero_neg {T : ℝ} (hT : 0<T) : response T 0<0 := by
  rw [response,inverse_split (-1) T 0 source_continuous]
  have A : 0<prim (-1) (w*source) 0 := by
    apply intervalIntegral.integral_pos (by norm_num : (-1:ℝ)<0) (cw.mul source_continuous).continuousOn
    · intro t _
      exact mul_nonneg (w_pos t).le (source_nonneg t)
    · refine ⟨-1/2,by norm_num,?_⟩
      change 0 < w (-1/2)*(w (-1/2)*cutoff (-1/2))
      rw [show cutoff (-1/2)=1/2 by norm_num [cutoff]]
      exact mul_pos (w_pos _) (mul_pos (w_pos _) (by norm_num))
  have B : prim 0 ((outerMode T)*source) T≤0 := by
    have H := intervalIntegral.integral_mono_on (μ:=volume) hT.le
      (((outerMode_continuous T).mul source_continuous).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable 0 T) (fun s hs =>
        mul_nonpos_of_nonpos_of_nonneg (outerMode_nonpos hs.2) (source_nonneg s))
    simpa [prim] using H
  exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos (outerMode_neg hT) A)
    (mul_nonpos_of_nonneg_of_nonpos (w_pos 0).le B)

/-- The functional acts on the solution, with fixed compact weight χ w. -/
def pairing (v : ℝ → ℝ) := prim (-1) (source*v) 1

def responseGram (T : ℝ) := pairing (response T)

/-- Strict negativity is proved from the real Green response; not a premise. -/
theorem responseGram_neg {T : ℝ} (hT : 1≤T) : responseGram T<0 := by
  have C : Continuous (fun t => -(source t*response T t)) :=
    (source_continuous.mul (response_continuous T)).neg
  have H : 0<∫ t in (-1:ℝ)..1, -(source t*response T t) := by
    apply intervalIntegral.integral_pos (by norm_num : (-1:ℝ)<1) C.continuousOn
    · intro t ht
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (source_nonneg t)
        (response_nonpos ht.1.le (ht.2.trans hT)))
    · refine ⟨0,by norm_num,?_⟩
      rw [source_zero_value,one_mul]
      exact neg_pos.mpr (response_zero_neg (by linarith))
  rw [intervalIntegral.integral_neg] at H
  exact neg_pos.mp H

end PDELibNextR9.OrthogonalKernel
