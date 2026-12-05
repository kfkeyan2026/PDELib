import PDELibNextR47.Bubble.MomentKernelAE

/-!
# An exact positive-radius representation of the original annular kernel

Original private PDELib R48 proofs by OpenAI Codex (contributor kernel_lip_r48).
Clamping the radius inside the genuine zero inner region does not alter the
original tent weight. A lower clamp of the scale supplies a globally positive
representation for later local estimates; equality with the actual kernel is
proved, not assumed. Inherited authors and notices are retained. Private use.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR48.KernelClamp
open PDELibNextR28.BubbleMomentModes (jacobi weight)
open PDELibNextR10.PhysicalOrthogonality (cutoffWeight logRadius)
open PDELibNextR7.TranslationCutoff (cutoff cutoff_zero)

/-- The tent itself vanishes below the actual inner annular radius. -/
theorem cutoff_log_eq_zero {δ r : ℝ} (hδ : 0<δ) (hr : 0<r)
    (hinner : r≤δ*Real.exp (-1)) : cutoff (Real.log (r/δ))=0 := by
  have hquot : r/δ≤Real.exp (-1) :=
    (div_le_iff₀ hδ).mpr (by simpa only [mul_comm] using hinner)
  have hl : Real.log (r/δ)≤-1 := by
    simpa only [Real.log_exp] using Real.log_le_log (div_pos hr hδ) hquot
  exact cutoff_zero ((by linarith : 1≤-Real.log (r/δ)).trans (neg_le_abs _))

/-- Exact identity, including the centre, with the original annular cutoff. -/
theorem cutoffWeight_eq_clamped {δ c : ℝ} (hδ : 0<δ) (hc : 0<c)
    (hinner : c≤δ*Real.exp (-1)) (z : ℂ) :
    cutoffWeight δ z = cutoff (Real.log (max c ‖z‖/δ))/(max c ‖z‖)^2 := by
  by_cases hr : c≤‖z‖
  · simp only [max_eq_right hr,cutoffWeight,logRadius]
  · have hz : ‖z‖≤c := (not_le.mp hr).le
    rw [PDELibNextR10.PhysicalSupport.cutoffWeight_inner hδ (hz.trans hinner),
      max_eq_left hz,cutoff_log_eq_zero hδ hc hinner,zero_div]

/-- Globally positive-scale/radius representation. It equals the unmodified
physical kernel wherever the two explicit inner-clamp conditions hold. -/
def clampedWeight (a c : ℝ) (i : Fin 3) (p : ℝ × ℂ) (x : ℂ) : ℝ :=
  cutoff (Real.log (max c ‖x-p.2‖ / max a p.1)) / (max c ‖x-p.2‖)^2 *
    jacobi (max a p.1) p.2 i x

theorem clampedWeight_eq_weight {a c : ℝ} (ha : 0<a) (hc : 0<c)
    (hinner : c≤a*Real.exp (-1)) (i : Fin 3) {p : ℝ × ℂ} (hp : a≤p.1) (x : ℂ) :
    clampedWeight a c i p x = weight p.1 p.2 i x := by
  have hδ : 0<p.1 := ha.trans_le hp
  have hsmall : c≤p.1*Real.exp (-1) :=
    hinner.trans (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
  rw [clampedWeight,max_eq_right hp,weight,cutoffWeight_eq_clamped hδ hc hsmall]

end PDELibNextR48.KernelClamp
