module

public import PDELib.Variational.PowerExtremal
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Topology.UnitInterval

/-! # A path-space mountain pass for superquadratic Sobolev energies

Paths start at zero and end at negative energy. Compact norm attainment
gives an extremal ray; a norm sphere separates zero from every admissible
endpoint. The maximum of the energy on the ray realizes the minimax. 
对紧值映射诱导的超二次幂能量计算路径极小极大值并取得临界点。
-/
@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal
namespace PDELib.Variational.MountainPass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- All path maxima for paths from zero to the negative sublevel of J. -/
def pathPeaks (J : H → ℝ) : Set ℝ :=
  {c | ∃ γ : C(unitInterval,H), γ 0 = 0 ∧ J (γ 1) < 0 ∧
    c = sSup (Set.range fun t => J (γ t))}

/-- A continuous linear change of coordinates preserves the whole set of
path maxima, including the negative endpoint condition. -/
theorem pathPeaks_comp_equiv {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃L[ℝ] B) (J : B → ℝ) :
    pathPeaks (J ∘ e) = pathPeaks J := by
  ext c
  constructor
  · rintro ⟨γ,h₀,h₁,rfl⟩
    exact ⟨⟨fun t => e (γ t), e.continuous.comp γ.continuous⟩, by simpa using congrArg e h₀,
      h₁, rfl⟩
  · rintro ⟨γ,h₀,h₁,rfl⟩
    refine ⟨⟨fun t => e.symm (γ t), e.symm.continuous.comp γ.continuous⟩, ?_, ?_, ?_⟩
    · simpa using congrArg e.symm h₀
    · simpa [Function.comp_def] using h₁
    · simp

omit [InnerProductSpace ℝ H] in
/-- Any continuous path with a negative-energy endpoint crosses the protecting
sphere, and its maximum is at least the energy barrier there. -/
theorem barrier_le_peak {J : H → ℝ} (hJ : Continuous J) {r b : ℝ} (hr : 0 ≤ r)
    (hball : ∀ z, ‖z‖ ≤ r → 0 ≤ J z) (hsphere : ∀ z, ‖z‖ = r → b ≤ J z)
    {c : ℝ} (hc : c ∈ pathPeaks J) : b ≤ c := by
  obtain ⟨γ,h0,h1,rfl⟩ := hc
  have he : r < ‖γ 1‖ := lt_of_not_ge (fun h => (hball _ h).not_gt h1)
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 γ.continuous.norm
    (show r ∈ Icc ‖γ 0‖ ‖γ 1‖ by simpa [h0] using And.intro hr he.le)
  exact (hsphere _ ht).trans (le_csSup (isCompact_range (hJ.comp γ.continuous)).bddAbove
    (mem_range_self t))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {q : ℝ}
  [Fact (1 ≤ ENNReal.ofReal q)]

/-- Dirichlet-type energy on a Hilbert space with L^q value map. -/
def energy (j : H →L[ℝ] Lp ℝ (ENNReal.ofReal q) μ) (u : H) : ℝ :=
  ‖u‖^2 / 2 - ‖j u‖^q / q

omit [Fact (1 ≤ ENNReal.ofReal q)] in
private theorem split_power {t : ℝ} (ht : 0 ≤ t) (hq : 2 < q) :
    t^q = t^(q-2) * t^2 := by
  rw [← Real.rpow_add_natCast' ht (n := 2) (by push_cast; linarith)]
  congr 1
  push_cast
  ring

omit [Fact (1 ≤ ENNReal.ofReal q)] in
private theorem profile_max {t : ℝ} (ht : 0 ≤ t) (hq : 2 < q) :
    t^2/2 - t^q/q ≤ 1/2 - 1/q := by
  have h := one_add_mul_self_le_rpow_one_add (s := t^2-1) (by nlinarith [sq_nonneg t])
    (p := q/2) (by linarith)
  rw [show 1 + (t^2-1) = t^2 by ring, ← Real.rpow_natCast_mul ht] at h
  rw [show (2 : ℕ) * (q/2) = q by push_cast; ring] at h
  apply (mul_le_mul_iff_of_pos_right (show 0 < q by linarith)).mp
  field_simp
  linarith

private theorem ray_energy (j : H →L[ℝ] Lp ℝ (ENNReal.ofReal q) μ) {u : H}
    (hbal : ‖j u‖^q = ‖u‖^2) {t : ℝ} (ht : 0 ≤ t) :
    energy j (t • u) = ‖u‖^2 * (t^2/2 - t^q/q) := by
  simp only [energy, map_smul, norm_smul, Real.norm_of_nonneg ht, mul_pow,
    Real.mul_rpow ht (norm_nonneg _), hbal]
  ring

private theorem line_power (hq : 2 < q) (j : H →L[ℝ] Lp ℝ (ENNReal.ofReal q) μ)
    (u v : H) (t : ℝ) :
    (∫ x, |j u x + t * j v x|^q ∂μ) = ‖j (u + t • v)‖^q := by
  rw [norm_power_eq_integral hq, map_add, map_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (j u) (t • j v), Lp.coeFn_smul t (j v)] with x ha hs
  simp only [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul]

/-- Differentiation along every Hilbert-space direction gives the full weak
Euler–Lagrange equation at a scaled Sobolev extremal. -/
theorem stationary (hq : 2 < q) (j : H →L[ℝ] Lp ℝ (ENNReal.ofReal q) μ) (u v : H)
    (hbest : ‖j u‖ = ‖j‖*‖u‖) (hu : 0 < ‖u‖) (hscale : ‖u‖^(q-2)*‖j‖^q = 1) :
    inner ℝ u v = ∫ x, |j u x|^(q-2) * j u x * j v x ∂μ := by
  let F (t : ℝ) := (∫ x, |j u x + t * j v x|^q ∂μ) - ‖j‖^q * (‖u + t • v‖^2)^(q/2)
  have hs (y : H) : (‖y‖^2)^(q/2) = ‖y‖^q := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have hmax : IsLocalMax F 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change F t ≤ F 0
    have h := Real.rpow_le_rpow (norm_nonneg _) (j.le_opNorm (u + t • v)) (show 0 ≤ q by linarith)
    simpa only [F, line_power hq, hs, zero_smul, add_zero, hbest, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      sub_self, sub_nonpos] using h
  have hline : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u
  have hd := (hasDerivAt_integral_abs_rpow_zero hq (Lp.memLp (j u)) (Lp.memLp (j v))).sub
    ((hline.norm_sq.rpow_const (p := q/2) (Or.inr (by linarith))).const_mul (‖j‖^q))
  have he := hmax.hasDerivAt_eq_zero hd
  simp only [zero_smul, add_zero] at he
  have hn : (‖u‖ ^ 2)^(q/2-1) = ‖u‖^(q-2) := by
    rw [← Real.rpow_natCast_mul hu.le]
    congr 1
    push_cast
    ring
  rw [hn] at he
  apply (mul_left_cancel₀ (show q ≠ 0 by linarith))
  linear_combination -he - (q * inner ℝ u v) * hscale

/-- The infimum of all continuous path maxima is attained and is strictly
positive. Its critical point solves the power-law weak equation against every
test. The radius is the explicit sharp-constant expression. -/
theorem exists_critical_at_pass [CompleteSpace H] (hq : 2 < q)
    (j : H →L[ℝ] Lp ℝ (ENNReal.ofReal q) μ) (hj : IsCompactOperator j) (hn : j ≠ 0) :
    ∃ u : H, j u ≠ 0 ∧ ‖u‖ = ‖j‖^(-q/(q-2)) ∧
      (∀ v : H, inner ℝ u v = ∫ x, |j u x|^(q-2) * j u x * j v x ∂μ) ∧
      0 < energy j u ∧ energy j u = (1/2 - 1/q)*‖u‖^2 ∧
      IsLeast (pathPeaks (energy j)) (energy j u) := by
  have hqpos : 0 < q := by linarith
  obtain ⟨w,hw,hjw⟩ := compact_norm_attained j hj hn
  have hC := norm_pos_iff.mpr hn
  let r := ‖j‖^(-q/(q-2))
  have hr : 0 < r := Real.rpow_pos_of_pos hC _
  have scale : r^(q-2) * ‖j‖^q = 1 := by
    rw [show r^(q-2) = ‖j‖^(-q) by dsimp [r]; rw [← Real.rpow_mul hC.le]; congr 1; field_simp]
    rw [← Real.rpow_add hC, neg_add_cancel, Real.rpow_zero]
  let u := r • w
  have hu : ‖u‖ = r := by simp [u, norm_smul, hr.le, hw]
  have hju : ‖j u‖ = ‖j‖*r := by simp [u, norm_smul, hr.le, hjw, mul_comm]
  have hbal : ‖j u‖^q = ‖u‖^2 := by
    rw [hu,hju,Real.mul_rpow hC.le hr.le, split_power hr.le hq]
    linear_combination r^2 * scale
  have hjval : energy j u = (1/2 - 1/q)*‖u‖^2 := by rw [energy,hbal]; ring
  have hcpos : 0 < energy j u := by
    rw [hjval, hu]
    exact mul_pos (sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hq)) (sq_pos_of_pos hr)
  refine ⟨u, norm_pos_iff.mp (hju ▸ mul_pos hC hr), hu, fun v => stationary hq j u v
    (hu ▸ hju) (hu ▸ hr) (hu ▸ scale), hcpos, hjval, ?_⟩
  have cont : Continuous (energy j) := by
    exact (continuous_norm.pow 2 |>.div_const 2).sub
      (((Real.continuous_rpow_const hqpos.le).comp j.continuous.norm).div_const q)
  have hball (z : H) (hz : ‖z‖ ≤ r) : 0 ≤ energy j z := by
    have hz' := Real.rpow_le_rpow (norm_nonneg _) hz (show 0 ≤ q-2 by linarith)
    have h := Real.rpow_le_rpow (norm_nonneg _) (j.le_opNorm z) hqpos.le
    rw [Real.mul_rpow hC.le (norm_nonneg _), split_power (norm_nonneg z) hq] at h
    have hz'' : ‖j‖^q * ‖z‖^(q-2) ≤ 1 := by
      rw [← scale, mul_comm (r^(q-2))]
      exact mul_le_mul_of_nonneg_left hz' (Real.rpow_nonneg hC.le _)
    have hh := mul_le_mul_of_nonneg_right hz'' (sq_nonneg ‖z‖)
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hqpos).mpr
    nlinarith [mul_nonneg (sq_nonneg ‖z‖) (sub_nonneg.mpr hq.le)]
  have hbar (z : H) (hz : ‖z‖ = r) : energy j u ≤ energy j z := by
    have hh := Real.rpow_le_rpow (norm_nonneg _) (j.le_opNorm z) hqpos.le
    rw [hz, ← hju] at hh
    unfold energy
    rw [hu,hz]
    exact sub_le_sub_left (div_le_div_of_nonneg_right hh hqpos.le) _
  have lower := @barrier_le_peak H _ (energy j) cont r (energy j u) hr.le hball hbar
  refine ⟨?_, fun _ hc => lower hc⟩
  let T := q^((q-2)⁻¹)
  have hT : 0 < T := Real.rpow_pos_of_pos hqpos _
  have hTq : T^(q-2) = q := Real.rpow_inv_rpow hqpos.le (by linarith)
  let γ : C(unitInterval,H) := ⟨fun t => ((t:ℝ)*T) • u,
    (continuous_subtype_val.mul continuous_const).smul continuous_const⟩
  have hγ0 : γ 0 = 0 := by change ((0:ℝ)*T) • u = 0; simp
  have hγ1 : energy j (γ 1) < 0 := by
    change energy j (((1:ℝ)*T) • u) < 0
    rw [one_mul,ray_energy j hbal hT.le, split_power hT.le hq, hTq]
    rw [hu]
    apply mul_neg_of_pos_of_neg (sq_pos_of_pos hr)
    field_simp
    nlinarith [sq_pos_of_pos hT]
  let M := sSup (Set.range fun t => energy j (γ t))
  have hM : M ∈ pathPeaks (energy j) := ⟨γ,hγ0,hγ1,rfl⟩
  have upper : M ≤ energy j u := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨t,rfl⟩
    change energy j (((t:ℝ)*T) • u) ≤ _
    rw [ray_energy j hbal (mul_nonneg t.property.1 hT.le),hjval,mul_comm (1/2-1/q)]
    exact mul_le_mul_of_nonneg_left (profile_max (mul_nonneg t.property.1 hT.le) hq) (sq_nonneg _)
  exact (le_antisymm upper (lower hM)) ▸ hM

end PDELib.Variational.MountainPass
