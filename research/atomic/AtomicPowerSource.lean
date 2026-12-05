import Prop28SourceLocalization
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# A common atomic limit for the two power sources

Private research. Original code for the source-measure step of Proposition 2.8.
The input is atomic convergence of the energy pairings, as in Proposition 2.6.
No PDE estimate, source limit, or coefficient extraction is supplied as input.
Uses the preceding private source-localization draft and Mathlib.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators

namespace PlanarLE.Prop28
variable {X : Type*} [MetricSpace X] {k : ℕ}

/-- A bounded continuous cardinal test at a finite collection of peaks. -/
def peakTest (a : Fin k → X) (i : Fin k) : ContinuousMap X ℝ :=
  ⟨fun x => ∏ j ∈ Finset.univ.erase i, min 1 (dist x (a j) / dist (a i) (a j)),
    continuous_finsetProd _ fun _j _ =>
      continuous_const.min ((continuous_id.dist continuous_const).div_const _)⟩

theorem peakTest_nonneg (a : Fin k → X) (i : Fin k) (x : X) :
    0 ≤ peakTest a i x := by
  change 0 ≤ ∏ j ∈ Finset.univ.erase i, min 1 (dist x (a j) / dist (a i) (a j))
  exact Finset.prod_nonneg fun j _ =>
    le_min zero_le_one (div_nonneg dist_nonneg dist_nonneg)

theorem peakTest_le_one (a : Fin k → X) (i : Fin k) (x : X) :
    peakTest a i x ≤ 1 := by
  change (∏ j ∈ Finset.univ.erase i, min 1 (dist x (a j) / dist (a i) (a j))) ≤ 1
  calc
    _ ≤ ∏ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
      Finset.prod_le_prod₀
        (fun j _ => le_min zero_le_one (div_nonneg dist_nonneg dist_nonneg))
        (fun j _ => min_le_left _ _)
    _ = _ := by simp

theorem peakTest_at (a : Fin k → X) (ha : Function.Injective a) (i j : Fin k) :
    peakTest a i (a j) = if i = j then 1 else 0 := by
  change (∏ l ∈ Finset.univ.erase i, min 1 (dist (a j) (a l) / dist (a i) (a l))) = _
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    apply Finset.prod_eq_one
    intro l hl
    have hil : i ≠ l := (Finset.ne_of_mem_erase hl).symm
    have hd : dist (a i) (a l) ≠ 0 := dist_ne_zero.mpr (fun e => hil (ha e))
    rw [div_self hd, min_self]
  · simp only [h, ite_false]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ j⟩) (by simp)

def peakInterpolant (a : Fin k → X) (f : ContinuousMap X ℝ) : ContinuousMap X ℝ :=
  ∑ i, f (a i) • peakTest a i

theorem peakInterpolant_at (a : Fin k → X) (ha : Function.Injective a)
    (f : ContinuousMap X ℝ) (j : Fin k) : peakInterpolant a f (a j) = f (a j) := by
  simp only [peakInterpolant, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, peakTest_at a ha, mul_ite, mul_one, mul_zero]
  simp

section Measure
variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

private theorem continuous_integrable {g : X → ℝ} (hg : Continuous g) :
    Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-- Build the actual test pairing by integration against a continuous density. -/
def densityPairing (g : ContinuousMap X ℝ) : ContinuousMap X ℝ →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x * g x ∂μ
  map_add' f h := by
    change (∫ x, (f x + h x) * g x ∂μ) = _
    simp only [add_mul]
    exact integral_add
      (continuous_integrable μ (f.continuous.mul g.continuous))
      (continuous_integrable μ (h.continuous.mul g.continuous))
  map_smul' t f := by
    change (∫ x, (t * f x) * g x ∂μ) = t * (∫ x, f x * g x ∂μ)
    simp only [mul_assoc, integral_const_mul]

def powerDensity (w : ContinuousMap X ℝ) (P p : ℝ) (hp : 0 ≤ p) :
    ContinuousMap X ℝ :=
  ⟨fun x => P * w x ^ p,
    continuous_const.mul ((Real.continuous_rpow_const hp).comp w.continuous)⟩

/-- Atomic energy pairings give both power source limits supported in the
same finite set of given peaks. Here their masses are nonnegative. Strict
positivity in the Lane–Emden application comes from the PDE flux identities. -/
theorem exists_atomic_power_source_subsequence
    (a : Fin k → X) (ha : Function.Injective a)
    (w : Fin 2 → ℕ → ContinuousMap X ℝ) (p : Fin 2 → ℕ → ℝ) (P : ℕ → ℝ)
    (hp : ∀ c, Tendsto (p c) atTop atTop) (hp₀ : ∀ c n, 0 ≤ p c n)
    (hP : ∀ n, 0 ≤ P n) (hscale : ∀ c n, P n ≤ 2 * p c n)
    (hw : ∀ c n x, 0 ≤ w c n x) (θ : Fin 2 → Fin k → ℝ)
    (hEnergy : ∀ c (f : ContinuousMap X ℝ),
      Tendsto (fun n => ∫ x, f x * (P n * w c n x ^ (p c n + 1)) ∂μ)
        atTop (𝓝 (∑ i, θ c i * f (a i)))) :
    ∃ (σ : ℕ → ℕ) (b : Fin 2 × Fin k → ℝ),
      StrictMono σ ∧ (∀ i, 0 ≤ b i) ∧
      ∀ c (f : ContinuousMap X ℝ),
        Tendsto (fun n => ∫ x, f x * (P (σ n) * w c (σ n) x ^ p c (σ n)) ∂μ)
          atTop (𝓝 (∑ i, b (c, i) * f (a i))) := by
  let src (c : Fin 2) (n : ℕ) :=
    powerDensity (w c n) (P n) (p c n) (hp₀ c n)
  let eng (c : Fin 2) (n : ℕ) :=
    powerDensity (w c n) (P n) (p c n + 1) (by linarith [hp₀ c n])
  let L (c : Fin 2) (n : ℕ) := densityPairing μ (src c n)
  have hs (c : Fin 2) (n : ℕ) : Integrable (fun x => P n * w c n x ^ p c n) μ :=
    continuous_integrable μ (src c n).continuous
  have he (c : Fin 2) (n : ℕ) : Integrable (fun x => P n * w c n x ^ (p c n + 1)) μ :=
    continuous_integrable μ (eng c n).continuous
  let C : ℝ := max (∑ i, θ 0 i) (∑ i, θ 1 i) + 1
  have hC (c : Fin 2) : (∑ i, θ c i) < C := by
    fin_cases c
    · dsimp [C]; linarith [le_max_left (∑ i, θ 0 i) (∑ i, θ 1 i)]
    · dsimp [C]; linarith [le_max_right (∑ i, θ 0 i) (∑ i, θ 1 i)]
  have hEb (c : Fin 2) : ∀ᶠ n in atTop,
      (∫ x, P n * w c n x ^ (p c n + 1) ∂μ) ≤ C := by
    have h := hEnergy c 1
    have h' : Tendsto (fun n => ∫ x, P n * w c n x ^ (p c n + 1) ∂μ)
        atTop (𝓝 (∑ i, θ c i)) := by
      simpa only [ContinuousMap.one_apply, one_mul, mul_one] using h
    exact ((tendsto_order.1 h').2 C (hC c)).mono fun _ hn => hn.le
  let B : ℝ := (μ Set.univ).toReal + 2 * C
  have hmass (c : Fin 2) : ∀ᶠ n in atTop,
      (∫ x, P n * w c n x ^ p c n ∂μ) ≤ B :=
    eventually_source_mass_le (hp c) (hp₀ c) hP (hscale c) (hw c) (hs c) (he c) (hEb c)
  have hBoth : ∀ᶠ n in atTop, ∀ c : Fin 2, (∫ x, P n * w c n x ^ p c n ∂μ) ≤ B := by
    filter_upwards [hmass 0, hmass 1] with n h0 h1
    intro c
    fin_cases c
    · exact h0
    · exact h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hBoth
  let A (n : ℕ) (j : Fin 2 × Fin k) := L j.1 (n + N) (peakTest a j.2)
  have hA (n : ℕ) (j : Fin 2 × Fin k) : 0 ≤ A n j ∧ A n j ≤ B := by
    change (0 ≤ ∫ x, peakTest a j.2 x * (P (n+N) * w j.1 (n+N) x ^ p j.1 (n+N)) ∂μ) ∧
      (∫ x, peakTest a j.2 x * (P (n+N) * w j.1 (n+N) x ^ p j.1 (n+N)) ∂μ) ≤ B
    have hnonneg (x : X) : 0 ≤ P (n+N) * w j.1 (n+N) x ^ p j.1 (n+N) :=
      mul_nonneg (hP _) (Real.rpow_nonneg (hw _ _ _) _)
    refine ⟨integral_nonneg (fun x => mul_nonneg (peakTest_nonneg a j.2 x) (hnonneg x)), ?_⟩
    refine le_trans ?_ (hN (n+N) (by omega) j.1)
    apply integral_mono_ae
      (continuous_integrable μ ((peakTest a j.2).continuous.mul (src j.1 (n+N)).continuous))
      (hs j.1 (n+N))
    exact ae_of_all _ fun x => mul_le_of_le_one_left (hnonneg x) (peakTest_le_one a j.2 x)
  obtain ⟨ρ, b, hρ, hpos, hlim⟩ := common_coefficient_subsequence A hA
  let σ (n : ℕ) := ρ n + N
  have hσ : StrictMono σ := fun _ _ h => Nat.add_lt_add_right (hρ h) N
  refine ⟨σ, b, hσ, hpos, ?_⟩
  intro c f
  let r := f - peakInterpolant a f
  let af : ContinuousMap X ℝ := ⟨fun x => |r x|, r.continuous.abs⟩
  have haf (i : Fin k) : af (a i) = 0 := by
    change |f (a i) - peakInterpolant a f (a i)| = 0
    rw [peakInterpolant_at a ha f i, sub_self, abs_zero]
  have hzero : (∑ i, θ c i * af (a i)) = 0 := by simp only [haf, mul_zero, Finset.sum_const_zero]
  have hEn := hEnergy c af
  rw [hzero] at hEn
  have hrAbs : Tendsto (fun n => |L c n r|) atTop (𝓝 0) :=
    signed_source_pairing_tends_zero (hp c) (hp₀ c) hP (hscale c) (hw c)
      (continuous_integrable μ af.continuous)
      (fun n => continuous_integrable μ (af.continuous.mul (src c n).continuous))
      (fun n => continuous_integrable μ (af.continuous.mul (eng c n).continuous))
      hEn
  have hr : Tendsto (fun n => L c n r) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hrAbs)
  have hrσ : Tendsto (fun n => L c (σ n) r) atTop (𝓝 0) := hr.comp hσ.tendsto_atTop
  have hc (i : Fin k) : Tendsto (fun n => L c (σ n) (peakTest a i)) atTop (𝓝 (b (c,i))) :=
    hlim (c,i)
  have hsum : Tendsto (fun n => ∑ i, f (a i) * L c (σ n) (peakTest a i))
      atTop (𝓝 (∑ i, f (a i) * b (c,i))) :=
    tendsto_finsetSum _ (fun i _ => (hc i).const_mul (f (a i)))
  have hsplit (n : ℕ) : L c (σ n) f =
      L c (σ n) r + ∑ i, f (a i) * L c (σ n) (peakTest a i) := by
    have hF : f = r + peakInterpolant a f := by dsimp only [r]; abel
    calc
      _ = L c (σ n) (r + peakInterpolant a f) := congrArg (L c (σ n)) hF
      _ = _ := by simp only [map_add, peakInterpolant, map_sum, map_smul, smul_eq_mul]
  have ht := hrσ.add hsum
  rw [zero_add] at ht
  have hsumComm : (∑ i, f (a i) * b (c,i)) = ∑ i, b (c,i) * f (a i) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hsumComm] at ht
  have ht' : Tendsto (fun n => L c (σ n) f) atTop (𝓝 (∑ i, b (c,i) * f (a i))) :=
    ht.congr' (Eventually.of_forall fun n => (hsplit n).symm)
  exact ht'

end Measure
end PlanarLE.Prop28
