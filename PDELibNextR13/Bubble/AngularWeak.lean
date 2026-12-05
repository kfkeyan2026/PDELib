import PDELibNextR13.Bubble.AngularChart
import PDELibNextR12.Bubble.GeneralWeakPhysical

/-!
# Genuine high weak equation in arbitrary angular charts

Original private PDELib R13 proofs, 2026. The existing actual high Green series
and original physical source satisfy the general joint C² test identity in
every angular chart, including charts crossing the principal argument seam.
The proof uses circle Fourier completeness and actual dominated convergence;
no rotated source or hypothesized weak equation is introduced. Cartesian
pullback, center removal and a finite global partition are not asserted here.
Inherited authors, sources and private-use provenance are preserved.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR13.AngularWeak
open PDELibNextR12 GeneralWeakTest GeneralWeakSeries GeneralWeakSource
open PDELibNextR11 HighWeakSeries HighWeakTensor PhysicalWeakSource PhysicalWeakTensor
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR10.HighHalfSeries
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR9.LocalHighMode (coefficients coefficients_continuous coefficient_bound)

private theorem summable_chart_scalar (M : ℝ) : Summable (fun k : ℕ => 2*M/((k:ℝ)+2)^2) := by
  convert PDELibNextR9.HighModeSeries.summable_majorant (M/6) using 1
  funext k;ring

/-- The complete modal source series equals the actual spatial high-source
pairing for a nonseparated C² compact test. -/
theorem source_hasSum {δ T M a : ℝ} (ξ : ℂ) (F : C(ℂ,ℝ))
    (hM : 0≤M) (hb : ∀b k t, t≤T → |angularSource δ ξ F (angularFamily b k) t|≤M)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hs : HasCompactSupport Φ)
    (hsub : tsupport Φ ⊆ cylinder T)
    (hchart : tsupport Φ ⊆ {z : ℝ × ℝ | z.2∈Ioo a (a+2*Real.pi)}) :
    HasSum (fun k : ℕ =>
      (∫z : ℝ × ℝ, angularSource δ ξ F (angularFamily true k) z.1*
        angularFamily true k z.2*Φ z ∂cylinderMeasure)+
      (∫z : ℝ × ℝ, angularSource δ ξ F (angularFamily false k) z.1*
        angularFamily false k z.2*Φ z ∂cylinderMeasure))
      (∫z : ℝ × ℝ, highSource δ ξ F z.1 z.2*Φ z ∂cylinderMeasure) := by
  have I₂ : Integrable (second false Φ) cylinderMeasure :=
    (second_continuous false hΦ).integrable_of_hasCompactSupport (second_compact false hs)
  have I : Integrable (fun t => ∫θ : ℝ, |second false Φ (t,θ)|) := by
    simpa only [Real.norm_eq_abs] using I₂.integral_norm_prod_left
  have H : HasSum (fun k : ℕ => ∫t : ℝ, testedMode δ ξ F (fun θ => Φ (t,θ)) k t)
      (∫t : ℝ, ∫θ : ℝ, highSource δ ξ F t θ*Φ (t,θ)) := by
    apply hasSum_integral_of_dominated_convergence
      (fun (k : ℕ) t => (2*M/((k:ℝ)+2)^2)*(∫θ : ℝ, |second false Φ (t,θ)|))
    · intro k
      exact (paired_integrable δ ξ F k hΦ.continuous hs).aestronglyMeasurable
    · intro k
      filter_upwards [] with t
      simpa only [Real.norm_eq_abs] using paired_bound ξ F hM hb hΦ hs hsub k t
    · filter_upwards [] with t
      exact (summable_chart_scalar M).mul_right _
    · simp_rw [tsum_mul_right]
      exact I.const_mul _
    · filter_upwards [] with t
      exact AngularChart.angular_hasSum δ ξ F t (GeneralWeakTest.angular_contDiff hΦ t).continuous
        (fun θ hθ => hchart (angular_tsupport Φ t hθ))
  have IS : Integrable (fun z : ℝ × ℝ => highSource δ ξ F z.1 z.2*Φ z) cylinderMeasure :=
    ((highSource_continuous δ ξ F).mul hΦ.continuous).integrable_of_hasCompactSupport hs.mul_left
  convert H using 1
  · funext k
    rw [integral_prod _ (modal_integrable δ ξ F true k hΦ.continuous hs),
      integral_prod _ (modal_integrable δ ξ F false k hΦ.continuous hs)]
    simp_rw [mul_assoc,integral_const_mul]
    exact (integral_add
      (by simpa only [mul_assoc,integral_const_mul] using
        (modal_integrable δ ξ F true k hΦ.continuous hs).integral_prod_left)
      (by simpa only [mul_assoc,integral_const_mul] using
        (modal_integrable δ ξ F false k hΦ.continuous hs).integral_prod_left)).symm
  · exact integral_prod _ IS


/-- Actual original-source high PDE for every compact joint C² test within the
interior logarithmic cylinder and angular chart. There is no separation of Φ,
no hypothesized density theorem and no premise equal to the desired PDE. -/
theorem physical_high_weak (D : Domain) {δ r T a : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hs : HasCompactSupport Φ)
    (hsub : tsupport Φ ⊆ cylinder T)
    (hchart : tsupport Φ ⊆ {z : ℝ × ℝ | z.2∈Ioo a (a+2*Real.pi)}) :
    (∫z : ℝ × ℝ,
      (series T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) z+
       series T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) z)*
       test Φ z ∂cylinderMeasure)=
    (∫z : ℝ × ℝ, highSource δ ξ (physicalData D (δ^2) ξ S) z.1 z.2*Φ z
      ∂cylinderMeasure) := by
  let F := extension D (sq_pos_of_pos hδ) ξ S hball
  have HC (b : Bool) : ∀k, Continuous (coefficients D hδ ξ S hball (angularFamily b) k) :=
    coefficients_continuous D hδ ξ S hball
      (fun k => (HighWeakTensor.angular_contDiff b ((k:ℝ)+2)).continuous)
  have HB (b : Bool) : ∀k t, t≤T → |angularSource δ ξ F (angularFamily b k) t|≤2*‖S‖ := by
    intro k t ht
    exact coefficient_bound D hδ ξ S hball hr ht (angularFamily b k)
      (fun θ _ => angular_bound b ((k:ℝ)+2) θ)
  have L := GeneralWeakSeries.both_series_weak (T:=T) (by positivity : 0≤2*‖S‖)
    (HC true) (HC false) (HB true) (HB false) hΦ hs hsub
  have R := source_hasSum ξ F (by positivity : 0≤2*‖S‖) HB hΦ hs hsub hchart
  have E := L.unique R
  refine E.trans ?_
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : Φ z=0
  · simp [hz]
  · rw [highSource_agrees D hδ ξ S hball hr (hsub (subset_tsupport Φ hz)) z.2]


end PDELibNextR13.AngularWeak
