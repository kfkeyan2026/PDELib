import PDELibNextR16.Bubble.ChannelMomentsAngular
import PDELibNextR15.Bubble.HighLinear

/-!
# Actual angular moments of the absolutely convergent high Green series

Original private PDELib R16 proofs, OpenAI Codex. A summable inverse-square
majorant proves interchange of the real angular integral and the actual Green
series. Low moments are derived from proved mode integrals, not assumed.
Inherited authors, source and personal research-use restrictions are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR16.ChannelMomentsSeries
open PDELibNextR11 HighWeakTensor
open PDELibNextR10 HighHalfLine HighHalfSeries
open PDELibNextR9.HighModeSeries (summable_majorant)

private theorem continuous_integrable {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    IntegrableOn ψ (Ioo (-Real.pi) Real.pi) :=
  (hψ.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    (show Ioo (-Real.pi) Real.pi ⊆ Icc (-Real.pi) Real.pi from fun _ h => ⟨h.1.le,h.2.le⟩)

theorem series_test_integrable (b : Bool) {T M t : ℝ} {g : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀k, Continuous (g k)) (hb : ∀k s, s≤T → |g k s|≤M)
    (ht : t≤T) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    IntegrableOn (fun θ => series T g (angularFamily b) (t,θ)*ψ θ)
      (Ioo (-Real.pi) Real.pi) := by
  have hc := series_continuousOn hM hg hb
    (fun k θ => angular_bound b ((k:ℝ)+2) θ)
    (fun k => (angular_contDiff b ((k:ℝ)+2)).continuous)
  exact continuous_integrable ((hc.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ht)).mul hψ)

/-- A true angular integral can pass through the actual high Green series. -/
theorem series_test_hasSum (b : Bool) {T M t : ℝ} {g : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀k, Continuous (g k)) (hb : ∀k s, s≤T → |g k s|≤M)
    (ht : t≤T) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    HasSum (fun k => ∫θ in Ioo (-Real.pi) Real.pi,
      modeTerm T g (angularFamily b) k (t,θ)*ψ θ)
      (∫θ in Ioo (-Real.pi) Real.pi,series T g (angularFamily b) (t,θ)*ψ θ) := by
  apply hasSum_integral_of_dominated_convergence
    (fun (k : ℕ) θ => (12*M/((k:ℝ)+2)^2)*‖ψ θ‖)
  · intro k
    exact (((modeTerm_continuous T hg
      (fun k => (angular_contDiff b ((k:ℝ)+2)).continuous) k).comp
        (continuous_const.prodMk continuous_id)).mul hψ).aestronglyMeasurable
  · intro k
    filter_upwards [] with θ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (modeTerm_bound hM hg hb (fun k θ => angular_bound b ((k:ℝ)+2) θ) k ht)
      (norm_nonneg _)
  · filter_upwards [] with θ
    exact (summable_majorant M).mul_right ‖ψ θ‖
  · simp_rw [tsum_mul_right]
    exact (continuous_integrable hψ).norm.const_mul _
  · filter_upwards [] with θ
    exact (summable_terms hM hg hb (fun k θ => angular_bound b ((k:ℝ)+2) θ) ht).hasSum.mul_right (ψ θ)

/-- Vanishing mode integrals imply a vanishing integral of the real series,
with summability and integrability established above. -/
theorem series_test_zero (b : Bool) {T M t : ℝ} {g : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀k, Continuous (g k)) (hb : ∀k s, s≤T → |g k s|≤M)
    (ht : t≤T) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hz : ∀k, (∫θ in Ioo (-Real.pi) Real.pi,angularFamily b k θ*ψ θ)=0) :
    (∫θ in Ioo (-Real.pi) Real.pi,series T g (angularFamily b) (t,θ)*ψ θ)=0 := by
  have H := series_test_hasSum b hM hg hb ht hψ
  have E (k : ℕ) : (∫θ in Ioo (-Real.pi) Real.pi,
      modeTerm T g (angularFamily b) k (t,θ)*ψ θ)=0 := by
    simp only [modeTerm,mul_assoc]
    rw [integral_const_mul,hz,mul_zero]
  simp_rw [E] at H
  exact H.unique hasSum_zero

theorem series_mean_zero (b : Bool) {T M t : ℝ} {g : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀k, Continuous (g k)) (hb : ∀k s, s≤T → |g k s|≤M)
    (ht : t≤T) :
    (∫θ in Ioo (-Real.pi) Real.pi,series T g (angularFamily b) (t,θ))=0 := by
  simpa only [mul_one] using series_test_zero b hM hg hb ht continuous_const
    (ψ:=fun _ => 1) (fun k => by simpa only [mul_one] using ChannelMomentsAngular.high_mean_zero b k)

theorem series_first_zero (b c : Bool) {T M t : ℝ} {g : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀k, Continuous (g k)) (hb : ∀k s, s≤T → |g k s|≤M)
    (ht : t≤T) :
    (∫θ in Ioo (-Real.pi) Real.pi,series T g (angularFamily b) (t,θ)*angular c 1 θ)=0 :=
  series_test_zero b hM hg hb ht (angular_contDiff c 1).continuous
    (ChannelMomentsAngular.high_first_zero b c)

end PDELibNextR16.ChannelMomentsSeries
