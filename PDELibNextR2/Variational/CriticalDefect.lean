module
public import PDELibNextR2.Variational.BrezisLieb
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! Critical mass splitting and the three-dimensional concentration threshold.
临界 L⁶ 质量缺陷与 Hilbert 能量缺陷相等时，正的缺陷至少为最佳嵌入常数的负三次方。 -/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology ENNReal InnerProductSpace
namespace PDELib.Variational.CriticalDefect
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Brezis–Lieb formulated for norms of Lᵖ classes, using almost-everywhere
convergence of their canonical representatives on an arbitrary measure space. -/
theorem lp_splitting {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (f : ℕ → Lp ℝ (ENNReal.ofReal p) μ) (g : Lp ℝ (ENNReal.ofReal p) μ)
    (B : ℝ≥0) (hb : ∀ n, ‖f n‖ ≤ B)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ‖f n‖^p - ‖f n-g‖^p - ‖g‖^p) atTop (𝓝 0) := by
  have bd (n : ℕ) : eLpNorm (f n) (ENNReal.ofReal p) μ ≤ (B : ℝ≥0∞) := by
    rw [← Lp.eNorm_def,← ofReal_norm]
    simpa using ENNReal.ofReal_le_ofReal (hb n)
  have s := (BrezisLieb.splitting_of_bounded hp B bd hae).2.2
  have hs (n : ℕ) : lpNorm ((f n : X → ℝ)-(g : X → ℝ)) (ENNReal.ofReal p) μ = ‖f n-g‖ := by
    rw [← toReal_eLpNorm,← eLpNorm_congr_ae (Lp.coeFn_sub (f n) g),← Lp.norm_def]
  simpa only [hs,← toReal_eLpNorm,← Lp.norm_def] using s

local instance : Fact (1 ≤ ENNReal.ofReal 6) := ⟨by norm_num⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic splitting requires only the weak pairing against the limit. -/
theorem norm_sq_splitting {u : ℕ → H} {v : H}
    (hw : Tendsto (fun n => inner ℝ (u n) v) atTop (𝓝 (inner ℝ v v))) :
    Tendsto (fun n => ‖u n‖^2 - ‖u n-v‖^2 - ‖v‖^2) atTop (𝓝 0) := by
  have h := (hw.sub_const (inner ℝ v v)).const_mul 2
  simp only [sub_self,mul_zero,real_inner_self_eq_norm_sq] at h
  apply h.congr
  intro n
  rw [norm_sub_sq_real]
  ring

/-- The residual mass/energy must either vanish or cross the critical
threshold. Strong compactness below threshold follows without assuming any
subsequence's defect or splitting law. -/
theorem strong_below_six
    (j : H →L[ℝ] Lp ℝ (ENNReal.ofReal 6) μ) {u : ℕ → H} {v : H} (B : ℝ≥0)
    (hb : ∀ n, ‖u n‖ ≤ B)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => j (u n) x) atTop (𝓝 (j v x)))
    (hw : Tendsto (fun n => inner ℝ (u n) v) atTop (𝓝 (inner ℝ v v)))
    {A : ℝ} (hkin : Tendsto (fun n => ‖u n‖^2) atTop (𝓝 A))
    (hbal : Tendsto (fun n => ‖u n‖^2-‖j (u n)‖^6) atTop (𝓝 0))
    (hv : ‖v‖^2 = ‖j v‖^6) (hsmall : ‖j‖^3 * A < 1) :
    Tendsto u atTop (𝓝 v) := by
  let t := A-‖v‖^2
  have eg : Tendsto (fun n => ‖u n-v‖^2) atTop (𝓝 t) := by
    have h := (hkin.sub (norm_sq_splitting hw)).sub_const (‖v‖^2)
    simp only [sub_zero] at h
    exact h.congr fun n => by ring
  have ms : Tendsto (fun n => ‖j (u n)‖^6 - ‖j (u n-v)‖^6 - ‖j v‖^6) atTop (𝓝 0) := by
    have h := lp_splitting (p := (6:ℝ)) (by norm_num) (fun n => j (u n)) (j v)
      (‖j‖₊ * B) (fun n => (j.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))) hae
    simpa only [map_sub, Real.rpow_ofNat] using h
  have md : Tendsto (fun n => ‖j (u n-v)‖^6) atTop (𝓝 t) := by
    have h := ((hkin.sub hbal).sub ms).sub_const (‖j v‖^6)
    simp only [sub_zero,← hv] at h
    exact h.congr fun n => by ring
  have hbd : t ≤ ‖j‖^6*t^3 := by
    apply le_of_tendsto_of_tendsto' md ((eg.pow 3).const_mul (‖j‖^6))
    intro n
    have h := pow_le_pow_left₀ (norm_nonneg _) (j.le_opNorm (u n-v)) 6
    simpa only [mul_pow,← pow_mul] using h
  have ht : 0 ≤ t := ge_of_tendsto' eg (fun n => sq_nonneg _)
  have hzero : t = 0 := by
    by_contra hn
    have ht0 := lt_of_le_of_ne ht (Ne.symm hn)
    have hh : ‖j‖^3*t < 1 := (mul_le_mul_of_nonneg_left
      (show t ≤ A by dsimp [t]; linarith [sq_nonneg ‖v‖]) (by positivity)).trans_lt hsmall
    have hl : (‖j‖^3*t)^2 < 1 := by nlinarith [mul_nonneg (by positivity : 0 ≤ ‖j‖^3*t) (sub_nonneg.mpr hh.le)]
    have := mul_lt_mul_of_pos_right hl ht0
    nlinarith only [this, hbd]
  rw [hzero] at eg
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := eg.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h

end PDELib.Variational.CriticalDefect
