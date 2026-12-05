module

public import PDELib.Variational.PowerMountainPass
public import Mathlib.MeasureTheory.Function.LpOrder

/-! # Palais–Smale compactness for the power energy
Small weak Euler–Lagrange residuals are uniform over unit energy tests. 
对紧嵌入诱导的幂次能量证明 Palais–Smale 序列具有强收敛子列。
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal
namespace PDELib.Variational.MountainPass

variable {X H : Type*} [MeasurableSpace X] {μ : Measure X} {q : ℝ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fact (1 ≤ ENNReal.ofReal q)]

/-- The integrated power nonlinearity paired with an L^q test. -/
def powerSourcePairing (a b : Lp ℝ (ENNReal.ofReal q) μ) : ℝ :=
  ∫ x, |a x|^(q-2) * a x * b x ∂μ

omit [Fact (1 ≤ ENNReal.ofReal q)] in
private theorem response_smul (a b : Lp ℝ (ENNReal.ofReal q) μ) (c : ℝ) :
    powerSourcePairing a (c • b) = c * powerSourcePairing a b := by
  rw [powerSourcePairing, powerSourcePairing, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c b] with x hx
  simp only [hx, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fact (1 ≤ ENNReal.ofReal q)] in
private theorem response_self (hq : 2 < q) (a : Lp ℝ (ENNReal.ofReal q) μ) :
    powerSourcePairing a a = ‖a‖^q := by
  rw [norm_power_eq_integral hq, powerSourcePairing]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change |a x|^(q-2)*a x*a x = |a x|^q
  rw [show |a x|^(q-2)*a x*a x = |a x|^(q-2)*|a x|^2 by rw [sq_abs]; ring,
    ← Real.rpow_add_natCast' (abs_nonneg _) (n := 2) (by push_cast; linarith)]
  congr 1
  push_cast
  ring

private theorem response_bound (hq : 2 < q) (a b : Lp ℝ (ENNReal.ofReal q) μ) :
    |powerSourcePairing a b| ≤ (‖a‖+1)^q * ‖b‖ := by
  have coarse (d : Lp ℝ (ENNReal.ofReal q) μ) : |powerSourcePairing a d| ≤ (‖a‖ + ‖d‖)^q := by
    let h := |a| + |d|
    have hae : ⇑h =ᵐ[μ] fun x => |a x| + |d x| := by
      filter_upwards [Lp.coeFn_add |a| |d|, Lp.coeFn_abs a, Lp.coeFn_abs d] with x ha hb hc
      simpa only [Pi.add_apply, hb, hc] using ha
    have hnorm : ‖h‖ ≤ ‖a‖+‖d‖ := by simpa [h, norm_abs_eq_norm] using norm_add_le |a| |d|
    have hmeas : Integrable (fun x => |h x|^q) μ := by
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (show 0 ≤ q by linarith)] using
        (Lp.memLp h).integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)) ENNReal.ofReal_ne_top
    calc
      _ ≤ ∫ x, abs (|a x|^(q-2) * a x * d x) ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, |h x|^q ∂μ := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hmeas
        filter_upwards [hae] with x hx
        have hpos : 0 ≤ |a x| + |d x| := add_nonneg (abs_nonneg _) (abs_nonneg _)
        change _ ≤ |h x|^q
        rw [hx, abs_of_nonneg hpos, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        calc
          _ ≤ (|a x|+|d x|)^(q-2) * (|a x|+|d x|) * (|a x|+|d x|) := by
            gcongr <;> linarith [abs_nonneg (a x),abs_nonneg (d x)]
          _ = (|a x|+|d x|)^q := by
            rw [mul_assoc, ← sq, ← Real.rpow_add_natCast' hpos (n := 2) (by push_cast; linarith)]
            congr 1
            push_cast
            ring
      _ = ‖h‖^q := (norm_power_eq_integral hq h).symm
      _ ≤ _ := Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith)
  by_cases hb : b = 0
  · subst b
    have hzero := response_smul a (0 : Lp ℝ (ENNReal.ofReal q) μ) 0
    simpa using hzero
  · have hbpos := norm_pos_iff.mpr hb
    have he := coarse (‖b‖⁻¹ • b)
    have hb₁ : ‖‖b‖⁻¹ • b‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le), inv_mul_cancel₀ hbpos.ne']
    rw [hb₁, response_smul, abs_mul, abs_of_pos (inv_pos.mpr hbpos)] at he
    exact (div_le_iff₀ hbpos).1 (by simpa [div_eq_inv_mul] using he)

private theorem bounded_subsequence {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace H] (j : H →L[ℝ] F) (hj : IsCompactOperator j) (u : ℕ → H) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hb : ∀ n, ‖u n‖ ≤ R)
    (hweak : ∀ n v, |inner ℝ (u n) v| ≤ δ n * ‖v‖ + K * ‖j v‖) :
    ∃ w : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 w) := by
  have hcompact := hj.isCompact_closure_image_closedBall R
  obtain ⟨y, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (x := fun n => j (u n)) (fun n => subset_closure ⟨u n, by simpa using hb n, rfl⟩)
  have hcauchy := hlim.cauchySeq
  have hsmall := hδ.comp hφ.tendsto_atTop
  have hc : CauchySeq (u ∘ φ) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let t := ε^2 / (4*R + 2*K + 1)
    have ht : 0 < t := div_pos (sq_pos_of_pos hε) (by linarith)
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hcauchy t ht
    obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hsmall t ht
    refine ⟨max N M, ?_⟩
    intro m hm n hn
    let v := u (φ m) - u (φ n)
    have hv : ‖v‖ ≤ 2*R := (norm_sub_le ..).trans (by linarith [hb (φ m),hb (φ n)])
    have hd : ‖j v‖ < t := by
      rw [show j v = j (u (φ m)) - j (u (φ n)) from map_sub .., ← dist_eq_norm]
      exact hN _ (le_trans (le_max_left ..) hm) _ (le_trans (le_max_left ..) hn)
    have hm' : δ (φ m) ≤ t := (le_abs_self _).trans (by simpa using (hM m (le_trans (le_max_right ..) hm)).le)
    have hn' : δ (φ n) ≤ t := (le_abs_self _).trans (by simpa using (hM n (le_trans (le_max_right ..) hn)).le)
    have hi (k : ℕ) (hk : δ (φ k) ≤ t) : |inner ℝ (u (φ k)) v| ≤ t*(2*R) + K*t :=
      (hweak (φ k) v).trans (add_le_add (mul_le_mul hk hv (norm_nonneg _) ht.le)
        (mul_le_mul_of_nonneg_left hd.le hK))
    have hsq : ‖v‖^2 ≤ 2*(t*(2*R) + K*t) := by
      have hid : ‖v‖^2 = inner ℝ (u (φ m)) v - inner ℝ (u (φ n)) v := by
        rw [← inner_sub_left,real_inner_self_eq_norm_sq]
      rw [hid]
      linarith [hi m hm',hi n hn', le_abs_self (inner ℝ (u (φ m)) v), neg_abs_le (inner ℝ (u (φ n)) v)]
    have hcancel : t * (4*R+2*K+1) = ε^2 := div_mul_cancel₀ _ (by linarith)
    change dist (u (φ m)) (u (φ n)) < ε
    rw [dist_eq_norm]
    change ‖v‖ < ε
    nlinarith [norm_nonneg v]
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨w,φ,hφ,hw⟩

/-- Palais–Smale compactness for the power energy. The scalar energy tends to
a finite level and the weak Euler–Lagrange residual tends to zero uniformly
over all unit energy tests. No a priori bound on the sequence is assumed. -/
theorem power_palais_smale [CompleteSpace H] (hq : 2 < q)
    (j : H →L[ℝ] Lp ℝ (ENNReal.ofReal q) μ) (hj : IsCompactOperator j)
    (u : ℕ → H) {level : ℝ} (hlevel : Tendsto (fun n => energy j (u n)) atTop (𝓝 level))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hres : ∀ n (v : H), |inner ℝ (u n) v - ∫ x, |j (u n) x|^(q-2) * j (u n) x * j v x ∂μ| ≤
      δ n * ‖v‖) :
    ∃ w : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 w) := by
  obtain ⟨B,hB,hBnd⟩ := (Metric.isBounded_range_of_tendsto _ hlevel).exists_pos_norm_le
  obtain ⟨D,hD,hDnd⟩ := (Metric.isBounded_range_of_tendsto _ hδ).exists_pos_norm_le
  have hqpos : 0 < q := by linarith
  let c : ℝ := 1/2 - 1/q
  have hc : 0 < c := sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hq)
  let R := max 1 ((B+D/q)/c)
  have hR : 0 ≤ R := le_trans zero_le_one (le_max_left ..)
  have bounded (n : ℕ) : ‖u n‖ ≤ R := by
    by_cases hua : ‖u n‖ ≤ 1
    · exact hua.trans (le_max_left ..)
    have hu : 1 ≤ ‖u n‖ := le_of_not_ge hua
    have h₁ := hres n (u n)
    change |inner ℝ (u n) (u n) - powerSourcePairing (j (u n)) (j (u n))| ≤ _ at h₁
    rw [response_self hq, real_inner_self_eq_norm_sq] at h₁
    have hε : δ n ≤ D := (le_abs_self _).trans (hDnd _ (mem_range_self n))
    have hE : energy j (u n) ≤ B := (le_abs_self _).trans (hBnd _ (mem_range_self n))
    have hlin : -(δ n * ‖u n‖) ≤ ‖u n‖^2 - ‖j (u n)‖^q := (abs_le.mp h₁).1
    have hmain : c*‖u n‖^2 ≤ B + (D/q)*‖u n‖ := by
      have hlin' := div_le_div_of_nonneg_right hlin hqpos.le
      have hDn := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hε hqpos.le) (norm_nonneg (u n))
      dsimp [energy] at hE
      dsimp [c]
      ring_nf at hE hlin' hDn ⊢
      linarith
    apply le_trans _ (le_max_right ..)
    apply (le_div_iff₀ hc).mpr
    apply (mul_le_mul_iff_of_pos_right (show 0 < ‖u n‖ by linarith)).mp
    nlinarith [mul_le_mul_of_nonneg_left hu hB.le]
  let K := (‖j‖ * R + 1)^q
  have hK : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  apply bounded_subsequence j hj u δ hδ hR hK bounded
  intro n v
  have h := hres n v
  change |inner ℝ (u n) v - powerSourcePairing (j (u n)) (j v)| ≤ _ at h
  have hr := response_bound hq (j (u n)) (j v)
  have hu := (j.le_opNorm (u n)).trans (mul_le_mul_of_nonneg_left (bounded n) (norm_nonneg j))
  have hKh : (‖j (u n)‖+1)^q ≤ K :=
    Real.rpow_le_rpow (by positivity) (add_le_add hu le_rfl) hqpos.le
  calc
    _ = |(inner ℝ (u n) v - powerSourcePairing (j (u n)) (j v)) + powerSourcePairing (j (u n)) (j v)| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h (hr.trans (mul_le_mul_of_nonneg_right hKh (norm_nonneg _)))

end PDELib.Variational.MountainPass
