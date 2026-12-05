module

public import PDELib.Variational.QuarticExtremal
public import PDELib.Variational.PowerVariation
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Superquadratic power-law variational solutions from compact Sobolev
embeddings. The Rayleigh maximizer is constructed via compact norm attainment. 
由紧嵌入的范数达到与实幂变分得到非零弱解。
-/
@[expose] public section

noncomputable section
open Filter MeasureTheory
open scoped ENNReal
namespace PDELib.Variational
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

omit [Fact (1 ≤ ENNReal.ofReal q)] in
theorem norm_power_eq_integral (hq : 2 < q) (f : Lp ℝ (ENNReal.ofReal q) μ) :
    ‖f‖^q = ∫ x, |f x|^q ∂μ := by
  have hp : 0 < q := by linarith
  rw [Lp.norm_def, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top (Lp.memLp f).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  apply Real.rpow_inv_rpow _ hp.ne'
  exact integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)

omit [CompleteSpace H] in
private theorem power_line (hq : 2 < q) (j : H →L[ℝ] Lp ℝ (ENNReal.ofReal q) μ)
    (w v : H) (t : ℝ) :
    (∫ x, |j w x + t * j v x|^q ∂μ) = ‖j (w + t • v)‖^q := by
  rw [norm_power_eq_integral hq, map_add, map_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (j w) (t • j v), Lp.coeFn_smul t (j v)] with x ha hs
  simp only [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul]

omit [CompleteSpace H] in
private theorem power_multiplier (hq : 2 < q) (j : H →L[ℝ] Lp ℝ (ENNReal.ofReal q) μ)
    (w : H) (hw : ‖w‖ = 1) (hjw : ‖j w‖ = ‖j‖) (v : H)
    (hd₁ : HasDerivAt (fun t : ℝ => ∫ x, |j w x + t * j v x|^q ∂μ)
      (q * ∫ x, |j w x|^(q-2) * j w x * j v x ∂μ) 0) :
    (∫ x, |j w x|^(q-2) * j w x * j v x ∂μ) = ‖j‖^q * inner ℝ w v := by
  let f (t : ℝ) := (∫ x, |j w x + t * j v x|^q ∂μ) - ‖j‖^q * ((‖w + t • v‖^2) ^ (q/2))
  have hmax : IsLocalMax f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change f t ≤ f 0
    have h := Real.rpow_le_rpow (norm_nonneg _) (j.le_opNorm (w + t • v)) (show 0 ≤ q by linarith)
    rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at h
    simp only [f, power_line hq, zero_smul, add_zero, hw, hjw, one_pow, Real.one_rpow,
      mul_one, sub_self, sub_nonpos]
    convert h using 2
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have hline : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add w
  have hR := hline.norm_sq.rpow_const (p := q/2) (Or.inr (by linarith))
  have hd := hd₁.sub (hR.const_mul (‖j‖^q))
  have he := hmax.hasDerivAt_eq_zero hd
  simp only [zero_smul, add_zero, hw, one_pow, Real.one_rpow, mul_one] at he
  have hs : q * ((∫ x, |j w x|^(q-2) * j w x * j v x ∂μ) - ‖j‖^q * inner ℝ w v) = 0 := by
    linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (by linarith))

/-- For each real exponent q > 2, every nonzero compact linear L^q value map
from a complete real Hilbert space admits a nonzero power-law weak solution. -/
theorem exists_nonzero_power (hq : 2 < q) (j : H →L[ℝ] Lp ℝ (ENNReal.ofReal q) μ)
    (hj : IsCompactOperator j) (hn : j ≠ 0) :
    ∃ u : H, j u ≠ 0 ∧ ∀ v : H, inner ℝ u v = ∫ x, |j u x|^(q-2) * j u x * j v x ∂μ := by
  obtain ⟨w, hw, hjw⟩ := compact_norm_attained j hj hn
  have hjpos : 0 < ‖j‖ := norm_pos_iff.mpr hn
  let c := ‖j‖ ^ (-q/(q-2))
  have hc : 0 < c := Real.rpow_pos_of_pos hjpos _
  have scale : c^(q-2) * ‖j‖^q = 1 := by
    rw [show c^(q-2) = ‖j‖^(-q) by dsimp [c]; rw [← Real.rpow_mul hjpos.le]; congr 1; field_simp]
    rw [← Real.rpow_add hjpos, neg_add_cancel, Real.rpow_zero]
  have hjw' : j w ≠ 0 := norm_pos_iff.mp (hjw ▸ hjpos)
  refine ⟨c • w, by simpa [hc.ne'] using hjw', ?_⟩
  intro v
  have he := power_multiplier hq j w hw hjw v (hasDerivAt_integral_abs_rpow_zero hq (Lp.memLp (j w)) (Lp.memLp (j v)))
  have ha : (∫ x, |j (c • w) x|^(q-2) * j (c • w) x * j v x ∂μ) =
      (c^(q-2)*c) * ∫ x, |j w x|^(q-2) * j w x * j v x ∂μ := by
    rw [← integral_const_mul, map_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c (j w)] with x hx
    simp only [hx, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc,
      Real.mul_rpow hc.le (abs_nonneg _)]
    ring
  rw [ha, he, real_inner_smul_left]
  linear_combination -c * inner ℝ w v * scale

end PDELib.Variational
