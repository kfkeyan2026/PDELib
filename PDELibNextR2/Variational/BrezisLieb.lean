module
public import PDELibNextR2.Variational.BrezisLiebRemainder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Brezis–Lieb splitting from boundedness and almost-everywhere convergence.
The limit's integrability and a uniform bound for residuals are consequences.
任意测度上的有界实值 Lᵖ 序列，包括 p=1。 -/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology ENNReal
namespace PDELib.Variational.BrezisLieb
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Convert the real Lᵖ seminorm into the integral of the p-th power. -/
theorem norm_power_eq_integral {p : ℝ} (hp : 0 < p) {f : X → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (lpNorm f (ENNReal.ofReal p) μ)^p = ∫ x, |f x|^p ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable,ENNReal.toReal_ofReal hp.le,← Real.rpow_mul]
  · simp [hp.ne',Real.norm_eq_abs]
  · exact integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _

/-- Full scalar Brezis–Lieb theorem: the almost-everywhere limit belongs
to Lᵖ, the absolute density error tends to zero in L¹, and the p-th powers
of the norms split. The measure need not be finite or σ-finite. -/
theorem splitting_of_bounded {p : ℝ} (hp : 1 ≤ p) {f : ℕ → X → ℝ} {g : X → ℝ}
    (B : ℝ≥0) (hb : ∀ n, eLpNorm (f n) (ENNReal.ofReal p) μ ≤ B)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    MemLp g (ENNReal.ofReal p) μ ∧
    Tendsto (fun n => ∫ x, abs (|f n x|^p - |f n x-g x|^p - |g x|^p) ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => (lpNorm (f n) (ENNReal.ofReal p) μ)^p -
      (lpNorm (f n-g) (ENNReal.ofReal p) μ)^p - (lpNorm g (ENNReal.ofReal p) μ)^p)
      atTop (𝓝 0) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hone : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hF (n : ℕ) : MemLp (f n) (ENNReal.ofReal p) μ := (hb n).trans_lt ENNReal.coe_lt_top
  have gm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hF n).aestronglyMeasurable) hae
  have gB := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hb)
    (fun n => (hF n).aestronglyMeasurable) gm hae
  have hG : MemLp g (ENNReal.ofReal p) μ := gB.trans_lt ENNReal.coe_lt_top
  have hZ (n : ℕ) : MemLp (f n-g) (ENNReal.ofReal p) μ := (hF n).sub hG
  have int {u : X → ℝ} (h : MemLp u (ENNReal.ofReal p) μ) : Integrable (fun x => |u x|^p) μ := by
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hp0.le] using
      h.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have mb (n : ℕ) : ∫ x, |f n x-g x|^p ∂μ ≤ ((B : ℝ)+B)^p := by
    change (∫ x, |(f n-g) x|^p ∂μ) ≤ _
    rw [← norm_power_eq_integral hp0 (hZ n)]
    apply Real.rpow_le_rpow lpNorm_nonneg _ hp0.le
    have hbound := (eLpNorm_sub_le (f := f n) (g := g) (μ := μ) hone).trans (add_le_add (hb n) gB)
    simpa only [toReal_eLpNorm,ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.coe_ne_top,
      ENNReal.coe_toReal] using ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩) hbound
  have ir (n : ℕ) : Integrable (fun x => |f n x-g x|^p) μ := int (hZ n)
  have r := brezis_lieb_remainder hp0 f g (fun n => int (hF n)) (int hG) ir hae _ mb
  have s := brezis_lieb_splitting hp0 f g (fun n => int (hF n)) (int hG) ir hae _ mb
  refine ⟨hG,r,?_⟩
  simpa only [norm_power_eq_integral hp0 (hF _),norm_power_eq_integral hp0 (hZ _),
    norm_power_eq_integral hp0 hG,Pi.sub_apply] using s

end PDELib.Variational.BrezisLieb
