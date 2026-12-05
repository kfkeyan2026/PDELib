import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Harmonic exponent weights in the local Lane–Emden Pohozaev identity

For private research use in PDELib. Original proof code based on the local
dilation identity in Proposition 2.8 of the supplied planar Lane–Emden manuscript.
The filter, ordered-field and limit lemmas are due to the Mathlib contributors.
-/

open Filter
open scoped Topology

namespace PlanarLE.Prop28.EnergyWeight

/-- Harmonic scale for the two nonlinear exponents. -/
noncomputable def scale (p q : ℝ) : ℝ := 2 * p * q / (p + q)

/-- The coefficient of the normalized local energy for the component of exponent p. -/
noncomputable def weight (p q : ℝ) : ℝ := scale p q / (p + 1)

private noncomputable def share (p q : ℝ) : ℝ := 2 * q / (p + q)

theorem scale_comm (p q : ℝ) : scale p q = scale q p := by
  unfold scale
  rw [add_comm q p]
  ring

theorem min_le_scale {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    min p q ≤ scale p q := by
  unfold scale
  apply (le_div_iff₀ (add_pos hp hq)).2
  rcases le_total p q with h | h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h)]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg hq.le (sub_nonneg.mpr h)]

theorem scale_tendsto_atTop {ι : Type*} {l : Filter ι} {p q : ι → ℝ}
    (hp : Tendsto p l atTop) (hq : Tendsto q l atTop) :
    Tendsto (fun i => scale (p i) (q i)) l atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_atTop.1 hp) b, (tendsto_atTop.1 hq) b,
      hp.eventually (eventually_gt_atTop 0), hq.eventually (eventually_gt_atTop 0)]
      with i hbp hbq hpi hqi
  exact (le_min hbp hbq).trans (min_le_scale hpi hqi)

private theorem share_bounds {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 ≤ share p q ∧ share p q ≤ 2 := by
  unfold share
  exact ⟨by positivity, (div_le_iff₀ (add_pos hp hq)).2 (by linarith)⟩

private theorem share_sum {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    share p q + share q p = 2 := by
  unfold share
  rw [add_comm q p]
  field_simp [(add_pos hp hq).ne']
  ring

private theorem weight_eq_share_sub {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    weight p q = share p q - share p q * (p + 1)⁻¹ := by
  unfold weight scale share
  field_simp [(add_pos hp hq).ne', (show p + 1 ≠ 0 by linarith)]
  ring

theorem weight_bounds {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 ≤ weight p q ∧ weight p q ≤ 2 := by
  have hs := share_bounds hp hq
  refine ⟨by unfold weight scale; positivity, ?_⟩
  rw [weight_eq_share_sub hp hq]
  exact (sub_le_self _ (mul_nonneg hs.1 (inv_nonneg.mpr (by linarith)))).trans hs.2

private theorem bounded_mul_null {ι : Type*} {l : Filter ι} {c x : ι → ℝ}
    (hc : ∀ᶠ i in l, 0 ≤ c i ∧ c i ≤ 2) (hx : Tendsto x l (𝓝 0)) :
    Tendsto (fun i => c i * x i) l (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun i => 2 * ‖x i‖) ?_
    (by simpa only [norm_zero, mul_zero] using hx.norm.const_mul 2)
  filter_upwards [hc] with i hi
  rw [Real.norm_eq_abs (c i * x i), Real.norm_eq_abs (x i), abs_mul, abs_of_nonneg hi.1]
  exact mul_le_mul_of_nonneg_right hi.2 (abs_nonneg _)

private theorem share_error_tendsto {ι : Type*} {l : Filter ι} {p q : ι → ℝ}
    (hp : Tendsto p l atTop) (hq : Tendsto q l atTop) :
    Tendsto (fun i => share (p i) (q i) * (p i + 1)⁻¹) l (𝓝 0) := by
  apply bounded_mul_null
  · filter_upwards [hp.eventually (eventually_gt_atTop 0),
      hq.eventually (eventually_gt_atTop 0)] with i hpi hqi
    exact share_bounds hpi hqi
  · exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 hp)

/-- The sum of the weights has a limit even when the exponent ratio oscillates. -/
theorem weight_sum_tendsto {ι : Type*} {l : Filter ι} {p q : ι → ℝ}
    (hp : Tendsto p l atTop) (hq : Tendsto q l atTop) :
    Tendsto (fun i => weight (p i) (q i) + weight (q i) (p i)) l (𝓝 2) := by
  have he := (share_error_tendsto hp hq).add (share_error_tendsto hq hp)
  have h : Tendsto (fun i => 2 -
      (share (p i) (q i) * (p i + 1)⁻¹ + share (q i) (p i) * (q i + 1)⁻¹)) l (𝓝 2) := by
    simpa only [zero_add, sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub he
  apply h.congr'
  filter_upwards [hp.eventually (eventually_gt_atTop 0),
      hq.eventually (eventually_gt_atTop 0)] with i hpi hqi
  rw [weight_eq_share_sub hpi hqi, weight_eq_share_sub hqi hpi]
  linarith [share_sum hpi hqi]

/-- The dilation limit uses only the common energy mass at the selected peak. -/
theorem pohozaev_energy_tendsto {ι : Type*} {l : Filter ι} {p q X Y : ι → ℝ} {θ : ℝ}
    (hp : Tendsto p l atTop) (hq : Tendsto q l atTop)
    (hX : Tendsto X l (𝓝 θ)) (hY : Tendsto Y l (𝓝 θ)) :
    Tendsto (fun i => 2 * (weight (p i) (q i) * X i + weight (q i) (p i) * Y i))
      l (𝓝 (4 * θ)) := by
  have hxy : Tendsto (fun i => X i - Y i) l (𝓝 0) := by simpa using hX.sub hY
  have hw : ∀ᶠ i in l, 0 ≤ weight (p i) (q i) ∧ weight (p i) (q i) ≤ 2 := by
    filter_upwards [hp.eventually (eventually_gt_atTop 0),
        hq.eventually (eventually_gt_atTop 0)] with i hpi hqi
    exact weight_bounds hpi hqi
  have h := ((bounded_mul_null hw hxy).add ((weight_sum_tendsto hp hq).mul hY)).const_mul 2
  rw [show 4 * θ = 2 * (0 + 2 * θ) by ring]
  apply h.congr'
  exact Eventually.of_forall fun i => by dsimp only; ring

/-- If U and V are the local integrals of u^(q+1) and v^(p+1), the expression
on the left is the scaled right hand side of the planar dilation identity. -/
theorem scaled_local_potential_tendsto {ι : Type*} {l : Filter ι} {p q U V : ι → ℝ} {θ : ℝ}
    (hp : Tendsto p l atTop) (hq : Tendsto q l atTop)
    (hU : Tendsto (fun i => scale (p i) (q i) * U i) l (𝓝 θ))
    (hV : Tendsto (fun i => scale (p i) (q i) * V i) l (𝓝 θ)) :
    Tendsto (fun i => 2 * scale (p i) (q i) ^ 2 *
      (U i / (q i + 1) + V i / (p i + 1))) l (𝓝 (4 * θ)) := by
  apply (pohozaev_energy_tendsto hp hq hV hU).congr'
  apply Eventually.of_forall
  intro i
  dsimp only [weight]
  rw [scale_comm (q i) (p i)]
  simp only [div_eq_mul_inv]
  ring

/-- On even indices p grows linearly and on odd indices quadratically. -/
noncomputable def alternatingP (n : ℕ) : ℝ :=
  if n % 2 = 0 then (n : ℝ) + 2 else ((n : ℝ) + 2) ^ 2

/-- The roles of the two exponents are exchanged on every successive index. -/
noncomputable def alternatingQ (n : ℕ) : ℝ :=
  if n % 2 = 0 then ((n : ℝ) + 2) ^ 2 else (n : ℝ) + 2

/-- A client with distinct varying masses approaching one, and exponent ratios
alternating between n+2 and its reciprocal. -/
theorem alternating_path_energy :
    Tendsto (fun n : ℕ => 2 *
      (weight (alternatingP n) (alternatingQ n) * (1 + ((n : ℝ) + 2)⁻¹) +
       weight (alternatingQ n) (alternatingP n) * (1 - ((n : ℝ) + 2)⁻¹))) atTop (𝓝 4) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hs (n : ℕ) : (n : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ 2 := by
    nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  have hp : Tendsto alternatingP atTop atTop := by
    apply tendsto_atTop_mono _ ht
    intro n
    unfold alternatingP
    split <;> first | exact le_rfl | exact hs n
  have hq : Tendsto alternatingQ atTop atTop := by
    apply tendsto_atTop_mono _ ht
    intro n
    unfold alternatingQ
    split <;> first | exact le_rfl | exact hs n
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ht
  have hx : Tendsto (fun n : ℕ => 1 + ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  have hy : Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  simpa only [mul_one] using pohozaev_energy_tendsto hp hq hx hy

end PlanarLE.Prop28.EnergyWeight
