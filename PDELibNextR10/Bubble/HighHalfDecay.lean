import PDELibNextR10.Bubble.HighHalfSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Inward decay of actual high angular inverses and their infinite series

Original private PDELib R10 proofs, 2026. The source must tend to zero at the
inward end: mere boundedness would be insufficient. The actual physical Fourier
coefficients meet this extra condition by their proved exponential profile
bound. Anchoring at a moving outer endpoint proves channel decay; mathlib's
Tannery theorem then proves decay of the whole value series, allowing an
arbitrary angular path. No second derivative or Cartesian C2 claim is made.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR10.HighHalfDecay
open PDELibNextR10.HighHalfLine
open PDELibNextR6.AngularGreen (q W)
open PDELibBubble.Jacobi (prim)

/-- The inner regular homogeneous mode actually decays. -/
theorem q_tendsto_zero {n : ℝ} (hn : 0<n) : Tendsto (q n) atBot (𝓝 0) := by
  have H : Tendsto (fun t : ℝ => (n+1)*Real.exp (n*t)) atBot (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply,id_eq] using
      (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hn).mpr tendsto_id)).const_mul (n+1)
  apply squeeze_zero_norm' _ H
  exact Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using q_bound hn.le t

/-- Changing the outer anchor changes the source by a regular homogeneous term. -/
theorem source_anchor {T A n t : ℝ} (hAT : A≤T) (htA : t≤A) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (q n*g) (Iic T)) :
    source T n g t=source A n g t +
      q n t * prim A (q (-n)*g) T / W n := by
  have hia := hi.mono_set (Iic_subset_Iic.mpr hAT)
  rw [source_eq_improper (htA.trans hAT) hg hi,source_eq_improper htA hg hia]
  have H : prim t (q (-n)*g) T=prim t (q (-n)*g) A+prim A (q (-n)*g) T := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (((q_continuous (-n)).mul hg).intervalIntegrable t A)
      (((q_continuous (-n)).mul hg).intervalIntegrable A T)).symm
  rw [H]
  ring

/-- Exact comparison with the same source and a smaller outer endpoint. -/
theorem inverse_anchor {T A n t : ℝ} (hAT : A≤T) (htA : t≤A) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (q n*g) (Iic T)) :
    inverse T n g t = inverse A n g t + q n t *
      (prim A (q (-n)*g) T/W n-source T n g T/q n T+source A n g A/q n A) := by
  unfold inverse
  rw [source_anchor hAT htA hg hi]
  ring

/-- A load which genuinely vanishes at the inner end has a vanishing actual
improper inverse. No uniform rate of decay is assumed. -/
theorem inverse_tendsto_zero {T n M : ℝ} (hn : 2≤n) (hM : 0≤M)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ s≤T, |g s|≤M)
    (hg0 : Tendsto g atBot (𝓝 0)) : Tendsto (inverse T n g) atBot (𝓝 0) := by
  have hn0 : 0<n := by linarith
  have hi := moment_integrable hn0 hM hg hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall : ∀ᶠ t in atBot, |g t|<ε*n^2/48 := by
    simpa only [Real.dist_eq,sub_zero] using (Metric.tendsto_nhds.mp hg0)
      (ε*n^2/48) (by positivity)
  obtain ⟨A,hA⟩ := eventually_atBot.mp hsmall
  let a := min A T
  have haT : a≤T := min_le_right _ _
  have hga : ∀ s≤a, |g s|≤ε*n^2/48 := fun s hs =>
    (hA s (hs.trans (min_le_left _ _))).le
  let c := prim a (q (-n)*g) T/W n-source T n g T/q n T+source a n g a/q n a
  have hqc : Tendsto (fun t => q n t*c) atBot (𝓝 0) := by
    simpa only [zero_mul] using (q_tendsto_zero hn0).mul_const c
  have hqsmall : ∀ᶠ t in atBot, |q n t*c|<ε/2 := by
    simpa only [Real.dist_eq,sub_zero] using (Metric.tendsto_nhds.mp hqc) (ε/2) (by positivity)
  filter_upwards [eventually_le_atBot a,hqsmall] with t hta hqt
  rw [Real.dist_eq,sub_zero,inverse_anchor haT hta hg hi]
  have H := inverse_bound hn hta (by positivity : 0≤ε*n^2/48) hg hga
  have E : 12*(ε*n^2/48)/n^2=ε/4 := by field_simp; ring
  rw [E] at H
  exact (abs_add_le _ _).trans_lt (by dsimp [c] at hqt; linarith)

open PDELibNextR10.HighHalfSeries

/-- Entire high-frequency value series vanish along arbitrary angular paths.
The radial parameter may approach minus infinity along any filter. -/
theorem series_inner_limit {α : Type*} {l : Filter α} {T M : ℝ}
    {g angular : ℕ → ℝ → ℝ} (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t≤T → |g k t|≤M) (ha : ∀ k θ, |angular k θ|≤1)
    (hg0 : ∀ k, Tendsto (g k) atBot (𝓝 0)) {radius : α → ℝ}
    (hr : Tendsto radius l atBot) (angle : α → ℝ) :
    Tendsto (fun x => series T g angular (radius x,angle x)) l (𝓝 0) := by
  have ht (k : ℕ) : Tendsto (fun x => modeTerm T g angular k (radius x,angle x)) l (𝓝 0) := by
    have H := (inverse_tendsto_zero (n:=(k:ℝ)+2)
      (by have := Nat.cast_nonneg (α:=ℝ) k; linarith) hM (hg k) (hb k) (hg0 k)).comp hr
    apply squeeze_zero_norm' _ H.norm
    refine Eventually.of_forall fun x => ?_
    simp only [modeTerm,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_left (ha k (angle x)) (abs_nonneg _)).trans_eq (mul_one _)
  have H := tendsto_tsum_of_dominated_convergence
    (PDELibNextR9.HighModeSeries.summable_majorant M) ht (show
      ∀ᶠ x in l, ∀ k, ‖modeTerm T g angular k (radius x,angle x)‖≤12*M/((k:ℝ)+2)^2 from by
        filter_upwards [hr.eventually (eventually_le_atBot T)] with x hx k
        exact modeTerm_bound hM hg hb ha k hx)
  simpa only [series,tsum_zero] using H

open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR7.PhysicalSourceNorm
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR9.LocalHighMode (coefficients coefficients_continuous coefficient_bound)

/-- Actual domain-source coefficients vanish inward by the physical profile,
not by an additional asymptotic assumption supplied by the user. -/
theorem physical_coefficient_limit (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {angular : ℕ → ℝ → ℝ}
    (ha : ∀ k θ, |angular k θ|≤1) (k : ℕ) :
    Tendsto (coefficients D hδ ξ S hball angular k) atBot (𝓝 0) := by
  have H : Tendsto (fun t : ℝ => (2*‖S‖)*Real.exp (2*t)) atBot (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply,id_eq] using (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos (by norm_num : (0:ℝ)<2)).mpr tendsto_id)).const_mul (2*‖S‖)
  apply squeeze_zero_norm' _ H
  filter_upwards [eventually_le_atBot T] with t ht
  rw [Real.norm_eq_abs]
  exact (angular_bound D hδ ξ S hball hr ht (angular k) (fun θ _ => ha k θ)).trans
    (mul_le_mul_of_nonneg_left (profile_le_exp_two t) (by positivity))

theorem physical_inverse_limit (D : Domain) {δ r n T : ℝ} (hδ : 0<δ) (hn : 2≤n) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {angular : ℕ → ℝ → ℝ}
    (hac : ∀ k, Continuous (angular k)) (ha : ∀ k θ, |angular k θ|≤1) (k : ℕ) :
    Tendsto (inverse T n (coefficients D hδ ξ S hball angular k)) atBot (𝓝 0) :=
  inverse_tendsto_zero hn (by positivity : 0≤2*‖S‖) (coefficients_continuous D hδ ξ S hball hac k)
    (fun s hs => coefficient_bound D hδ ξ S hball hr hs (angular k) (fun θ _ => ha k θ))
    (physical_coefficient_limit D hδ ξ S hball hr ha k)

/-- The complete higher-mode value series of a single physical source decays
inward even when the angular path oscillates arbitrarily. -/
theorem physical_series_limit {α : Type*} {l : Filter α}
    (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {angular : ℕ → ℝ → ℝ}
    (hac : ∀ k, Continuous (angular k)) (ha : ∀ k θ, |angular k θ|≤1)
    {radius : α → ℝ} (hradius : Tendsto radius l atBot) (angle : α → ℝ) :
    Tendsto (fun x => series T (coefficients D hδ ξ S hball angular) angular
      (radius x,angle x)) l (𝓝 0) :=
  series_inner_limit (by positivity : 0≤2*‖S‖) (coefficients_continuous D hδ ξ S hball hac)
    (fun k t ht => coefficient_bound D hδ ξ S hball hr ht (angular k) (fun θ _ => ha k θ))
    ha (physical_coefficient_limit D hδ ξ S hball hr ha) hradius angle

end PDELibNextR10.HighHalfDecay
