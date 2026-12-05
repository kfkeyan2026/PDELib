module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Concentration functions for sequences of measures

For a fixed finite positive total mass, extract a subsequence on which the
largest mass of a ball converges at every natural radius. The supremum over
radii of the resulting monotone profile determines three alternatives. In the
intermediate case the inner ball and the larger ball have the same center, and
the larger radius can be prescribed arbitrarily after the inner radius is fixed. 
以移动球质量刻画测度序列的消失、聚集及中间质量三种情形。
-/

@[expose] public section
noncomputable section
namespace PDELib.Variational.ConcentrationFunction

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Supremal mass contained in an open ball of radius `r`. -/
def ballMass (μ : Measure X) (r : ℕ) : ℝ≥0∞ := ⨆ x, μ (ball x r)

theorem ballMass_mono (μ : Measure X) : Monotone (ballMass μ) :=
  fun _ _ h => iSup_mono fun _ => measure_mono (ball_subset_ball (Nat.cast_le.mpr h))

theorem ballMass_le_total (μ : Measure X) (r : ℕ) : ballMass μ r ≤ μ univ :=
  iSup_le fun _ => measure_mono (subset_univ _)

/-- One subsequence gives convergence at every natural radius, including a
monotone limit profile and its limit as the radius tends to infinity. -/
theorem exists_profile (μ : ℕ → Measure X) {M : ℝ≥0∞} (hm : ∀ n, μ n univ ≤ M) :
    ∃ (k : ℕ → ℕ) (q : ℕ → ℝ≥0∞), StrictMono k ∧ Monotone q ∧
      (∀ r, Tendsto (fun n => ballMass (μ (k n)) r) atTop (𝓝 (q r))) ∧
      (⨆ r, q r) ≤ M ∧ Tendsto q atTop (𝓝 (⨆ r, q r)) := by
  obtain ⟨q, k, hk, ht⟩ := CompactSpace.tendsto_subseq (fun n r => ballMass (μ n) r)
  have hq (r : ℕ) : Tendsto (fun n => ballMass (μ (k n)) r) atTop (𝓝 (q r)) :=
    ht.apply_nhds r
  have hmono : Monotone q := fun r s hrs =>
    le_of_tendsto_of_tendsto' (hq r) (hq s) (fun n => ballMass_mono (μ (k n)) hrs)
  exact ⟨k, q, hk, hmono, hq, iSup_le fun r =>
    le_of_tendsto (hq r) (Eventually.of_forall fun n =>
      (ballMass_le_total (μ (k n)) r).trans (hm (k n))), tendsto_atTop_iSup hmono⟩

/-- Some fixed radius eventually captures more than any specified mass below
the limiting concentration. Centers may depend on the subsequence index. -/
private theorem capture_below {μ : ℕ → Measure X} {k : ℕ → ℕ} {q : ℕ → ℝ≥0∞}
    (hq : ∀ r, Tendsto (fun n => ballMass (μ (k n)) r) atTop (𝓝 (q r)))
    {a : ℝ≥0∞} (ha : a < ⨆ r, q r) :
    ∃ r : ℕ, ∀ᶠ n in atTop, ∃ x, a < μ (k n) (ball x r) := by
  obtain ⟨r, hr⟩ := lt_iSup_iff.mp ha
  exact ⟨r, ((hq r).eventually (Ioi_mem_nhds hr)).mono fun _ h => lt_iSup_iff.mp h⟩

/-- Choosing the subsequence once gives one of three conclusions.

* Vanishing: the supremum over centers tends to zero at each fixed radius.
* Full capture: each smaller mass is eventually captured in one fixed radius.
* Intermediate mass: given thresholds bracketing the mass, some fixed inner
  radius captures more than the lower threshold. At every prescribed larger
  radius, a concentric ball simultaneously captures less than the upper one.
  The starting index may depend on this larger radius. The annulus has mass at most the gap between the thresholds,
  and the exterior has mass at least the total minus the upper threshold. -/
theorem subsequence_mass_alternatives [OpensMeasurableSpace X] (μ : ℕ → Measure X) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hm : ∀ n, μ n univ = M) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ((∀ r : ℕ, Tendsto (fun n => ballMass (μ (k n)) r) atTop (𝓝 0)) ∨
       (∀ a : ℝ≥0∞, a < M → ∃ r : ℕ, ∀ᶠ n in atTop, ∃ x, a < μ (k n) (ball x r)) ∨
       ∃ α : ℝ≥0∞, 0 < α ∧ α < M ∧
         ∀ a b : ℝ≥0∞, a < α → α < b → ∃ r : ℕ, ∀ R : ℕ, r ≤ R →
           ∀ᶠ n in atTop, ∃ x, a < μ (k n) (ball x r) ∧ μ (k n) (ball x R) < b ∧
             μ (k n) (ball x R \ ball x r) ≤ b - a ∧ M - b ≤ μ (k n) (ball x R)ᶜ) := by
  obtain ⟨k, q, hk, _, hq, hle, _⟩ := exists_profile μ (fun n => (hm n).le)
  refine ⟨k, hk, ?_⟩
  by_cases hzero : (⨆ r, q r) = 0
  · left
    intro r
    have hz : q r = 0 := nonpos_iff_eq_zero.mp (hzero ▸ le_iSup q r)
    simpa only [hz] using hq r
  by_cases hfull : (⨆ r, q r) = M
  · exact Or.inr (Or.inl (fun _ ha => capture_below hq (hfull.symm ▸ ha)))
  right; right
  refine ⟨⨆ r, q r, pos_iff_ne_zero.mpr hzero, lt_of_le_of_ne hle hfull, ?_⟩
  intro a b ha hb
  obtain ⟨r, hr⟩ := capture_below hq ha
  refine ⟨r, fun R hrR => ?_⟩
  have hout := (hq R).eventually (Iio_mem_nhds ((le_iSup q R).trans_lt hb))
  filter_upwards [hr, hout] with n hn houter
  obtain ⟨x, hx⟩ := hn
  have hR : μ (k n) (ball x R) < b :=
    (le_iSup (fun y => μ (k n) (ball y R)) x).trans_lt houter
  have fin (s : Set X) : μ (k n) s ≠ ⊤ :=
    ne_top_of_le_ne_top (hm (k n) ▸ hM) (measure_mono (subset_univ s))
  refine ⟨x, hx, hR, ?_, ?_⟩
  · rw [measure_sdiff (ball_subset_ball (Nat.cast_le.mpr hrR)) measurableSet_ball.nullMeasurableSet
      (fin _)]
    exact tsub_le_tsub hR.le hx.le
  · rw [measure_compl measurableSet_ball (fin _), hm]
    exact tsub_le_tsub_left hR.le M

end PDELib.Variational.ConcentrationFunction
