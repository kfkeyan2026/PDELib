module

public import PDELib.Variational.PowerPalaisSmale
public import Mathlib.Analysis.Convex.Deriv

/-! Closedness of the power Euler–Lagrange equation at a Palais–Smale limit. 
幂次能量的 Palais–Smale 强极限满足全部测试函数的临界点方程，并在山路值构造非平稳逼近序列。
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace PDELib.Variational.MountainPass
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X} {q : ℝ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fact (1 ≤ ENNReal.ofReal q)]

omit [Fact (1 ≤ ENNReal.ofReal q)] in
private theorem derivative_norm_line (hq : 2 < q) (a b : Lp ℝ (ENNReal.ofReal q) μ) :
    HasDerivAt (fun t : ℝ => ‖a + t • b‖^q) (q*powerSourcePairing a b) 0 := by
  have line (t : ℝ) : ‖a + t • b‖^q = ∫ x, |a x + t*b x|^q ∂μ := by
    rw [norm_power_eq_integral hq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add a (t • b), Lp.coeFn_smul t b] with x ha hb
    simp only [ha, Pi.add_apply, hb, Pi.smul_apply, smul_eq_mul]
  simp_rw [line]
  exact hasDerivAt_integral_abs_rpow_zero hq (Lp.memLp a) (Lp.memLp b)

private theorem support_power (hq : 2 < q) (a b : Lp ℝ (ENNReal.ofReal q) μ) :
    q*powerSourcePairing a b ≤ ‖a+b‖^q - ‖a‖^q := by
  have hconv : ConvexOn ℝ univ (fun t : ℝ => ‖a + t • b‖^q) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ s t hs ht hst
    have hi : a + (s*x+t*y) • b = s • (a+x•b) + t • (a+y•b) := by
      nth_rw 1 [← one_smul ℝ a, ← hst]
      module
    change ‖a + (s*x+t*y) • b‖^q ≤ _
    rw [hi]
    have hb := norm_add_le (s • (a+x•b)) (t • (a+y•b))
    simp only [norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht] at hb
    exact (Real.rpow_le_rpow (norm_nonneg _) hb (by linarith)).trans
      ((convexOn_rpow (show 1 ≤ q by linarith)).2 (norm_nonneg (a+x•b)) (norm_nonneg (a+y•b)) hs ht hst)
  have he := hconv.le_slope_of_hasDerivWithinAt_Ioi (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
    zero_lt_one (derivative_norm_line hq a b).hasDerivWithinAt
  simpa [slope_def_field] using he

private theorem weak_at_limit (hq : 2 < q) (j : H →L[ℝ] Lp ℝ (ENNReal.ofReal q) μ)
    (u : ℕ → H) {w : H} (hw : Tendsto u atTop (𝓝 w)) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hr : ∀ n (v : H),
      |inner ℝ (u n) v - powerSourcePairing (j (u n)) (j v)| ≤ δ n * ‖v‖) :
    ∀ v : H, inner ℝ w v = powerSourcePairing (j w) (j v) := by
  have hqp : 0 < q := by linarith
  have supp (z : H) : q*inner ℝ w (z-w) ≤ ‖j z‖^q - ‖j w‖^q := by
    have hcomp := (Real.continuous_rpow_const hqp.le).tendsto (‖j w‖)
    have ha := hcomp.comp (j.continuous.continuousAt.tendsto.comp hw).norm
    have hu : Tendsto (fun n => z-u n) atTop (𝓝 (z-w)) := tendsto_const_nhds.sub hw
    have hL := (hw.inner hu).const_mul q
    have hR := ((tendsto_const_nhds (x := ‖j z‖^q)).sub ha).add ((hδ.mul hu.norm).const_mul q)
    have he := le_of_tendsto_of_tendsto hL hR (Eventually.of_forall (fun n => by
      have h₁ := support_power hq (j (u n)) (j (z-u n))
      rw [map_sub, add_sub_cancel] at h₁
      have h₂ := (abs_le.mp (hr n (z-u n))).2
      rw [map_sub] at h₂
      change q*inner ℝ (u n) (z-u n) ≤ ‖j z‖^q - ‖j (u n)‖^q + q*(δ n*‖z-u n‖)
      linarith [mul_le_mul_of_nonneg_left h₂ hqp.le]))
    simpa using he
  intro v
  let f := fun t : ℝ => ‖j w + t • j v‖^q - (q*inner ℝ w v)*t
  have hmin : IsLocalMin f 0 := by
    apply Eventually.of_forall
    intro t
    have h := supp (w + t • v)
    simp only [add_sub_cancel_left, inner_smul_right, map_add, map_smul] at h
    change f 0 ≤ f t
    simp only [f,zero_smul,add_zero,mul_zero,sub_zero]
    nlinarith
  have hd := (derivative_norm_line hq (j w) (j v)).sub ((hasDerivAt_id' (0:ℝ)).const_mul (q*inner ℝ w v))
  have he := hmin.hasDerivAt_eq_zero hd
  apply mul_left_cancel₀ (a := q) hqp.ne'
  linarith

/-- Every Palais–Smale sequence for a compact power energy admits a strongly
convergent subsequence, with a weak critical limit at the original energy level. -/
theorem power_palais_smale_critical [CompleteSpace H] (hq : 2 < q)
    (j : H →L[ℝ] Lp ℝ (ENNReal.ofReal q) μ) (hj : IsCompactOperator j)
    (u : ℕ → H) {level : ℝ} (hlevel : Tendsto (fun n => energy j (u n)) atTop (𝓝 level))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hres : ∀ n (v : H), |inner ℝ (u n) v - ∫ x, |j (u n) x|^(q-2) * j (u n) x * j v x ∂μ| ≤
      δ n * ‖v‖) :
    ∃ w : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 w) ∧
      energy j w = level ∧ ∀ v : H, inner ℝ w v = ∫ x, |j w x|^(q-2) * j w x * j v x ∂μ := by
  obtain ⟨w,φ,hφ,hw⟩ := power_palais_smale hq j hj u hlevel δ hδ hres
  have cont : Continuous (energy j) :=
    (continuous_norm.pow 2 |>.div_const 2).sub
      (((Real.continuous_rpow_const (show 0 ≤ q by linarith)).comp j.continuous.norm).div_const q)
  exact ⟨w,φ,hφ,hw,tendsto_nhds_unique (cont.continuousAt.tendsto.comp hw) (hlevel.comp hφ.tendsto_atTop),
    weak_at_limit hq j (u ∘ φ) hw (δ ∘ φ) (hδ.comp hφ.tendsto_atTop) (fun n => hres (φ n))⟩

/-- Nonconstant radial approximants at the mountain-pass level. Their weak
Euler–Lagrange errors vanish uniformly on the unit energy ball. -/
theorem exists_minimax_sequence [CompleteSpace H] (hq : 2 < q)
    (j : H →L[ℝ] Lp ℝ (ENNReal.ofReal q) μ) (hj : IsCompactOperator j) (hn : j ≠ 0) :
    ∃ (u : H) (U : ℕ → H) (δ : ℕ → ℝ), IsLeast (pathPeaks (energy j)) (energy j u) ∧
      0 < energy j u ∧ (∀ n, U n ≠ u) ∧ Tendsto U atTop (𝓝 u) ∧
      Tendsto (fun n => energy j (U n)) atTop (𝓝 (energy j u)) ∧
      Tendsto δ atTop (𝓝 0) ∧ ∀ n (v : H),
        |inner ℝ (U n) v - ∫ x, |j (U n) x|^(q-2) * j (U n) x * j v x ∂μ| ≤ δ n * ‖v‖ := by
  obtain ⟨u,hju,_,hweak,hpos,_,hpass⟩ := exists_critical_at_pass hq j hj hn
  have hu : u ≠ 0 := fun h => hju (h ▸ map_zero j)
  let t (n : ℕ) : ℝ := 1 + 1/((n:ℝ)+1)
  have ht (n : ℕ) : 1 < t n := by
    change 1 < 1 + 1/((n:ℝ)+1)
    linarith [show 0 < 1/((n:ℝ)+1) by positivity]
  have htend : Tendsto t atTop (𝓝 1) := by
    simpa [t] using (tendsto_const_nhds (x := (1:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  let U (n : ℕ) := t n • u
  let δ (n : ℕ) := |t n - (t n)^(q-2)*t n| * ‖u‖
  have hU : Tendsto U atTop (𝓝 u) := by simpa [U] using htend.smul (tendsto_const_nhds (x := u))
  have cont : Continuous (energy j) :=
    (continuous_norm.pow 2 |>.div_const 2).sub
      (((Real.continuous_rpow_const (show 0 ≤ q by linarith)).comp j.continuous.norm).div_const q)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hp := (Real.continuous_rpow_const (show 0 ≤ q-2 by linarith)).continuousAt.tendsto.comp htend
    simpa [δ] using (htend.sub (hp.mul htend)).abs.mul_const ‖u‖
  refine ⟨u,U,δ,hpass,hpos,?_,hU,cont.continuousAt.tendsto.comp hU,hδ,?_⟩
  · intro n h
    have hz : (t n - 1) • u = 0 := by rw [sub_smul, one_smul]; exact sub_eq_zero.mpr h
    exact (smul_ne_zero (sub_ne_zero.mpr (ht n).ne') hu) hz
  · intro n v
    have hs : 0 < t n := zero_lt_one.trans (ht n)
    have hpow : (∫ x, |j (U n) x|^(q-2) * j (U n) x * j v x ∂μ) =
        ((t n)^(q-2)*t n) * ∫ x, |j u x|^(q-2)*j u x*j v x ∂μ := by
      rw [← integral_const_mul]
      change (∫ x, |j (t n • u) x|^(q-2) * j (t n • u) x * j v x ∂μ) = _
      rw [map_smul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul (t n) (j u)] with x hx
      simp only [hx, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs,
        Real.mul_rpow hs.le (abs_nonneg _)]
      ring
    rw [hpow, ← hweak, show inner ℝ (U n) v = t n * inner ℝ u v from real_inner_smul_left ..,
      ← sub_mul, abs_mul]
    dsimp [δ]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (abs_nonneg _)

end PDELib.Variational.MountainPass
