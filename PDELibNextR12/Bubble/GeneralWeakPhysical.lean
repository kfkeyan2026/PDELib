import PDELibNextR12.Bubble.GeneralWeakSource

/-!
# Actual physical high-source PDE for arbitrary compact C² chart tests

Original private PDELib R12 proofs, 2026. The true infinite sine and cosine Green
series is tested against an arbitrary two-variable compact C² function. The
right side uses the same original domain source, with precisely 0,±1 removed.
This removes the R11 separation restriction without assuming tensor density.
The result is still in logarithmic coordinates away from the physical center;
Cartesian weak pullback, center removability and full domain inverse are not
asserted. Inherited authors, sources and private-use restrictions are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR12.GeneralWeakPhysical
open PDELibNextR12 GeneralWeakTest GeneralWeakSeries GeneralWeakSource
open PDELibNextR11 HighWeakSeries HighWeakTensor PhysicalWeakSource PhysicalWeakTensor
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR10.HighHalfSeries
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR9.LocalHighMode (coefficients coefficients_continuous coefficient_bound)

private theorem source_eq (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {Φ : ℝ × ℝ → ℝ} (hsub : tsupport Φ ⊆ cylinder T) :
    (fun z : ℝ × ℝ => highSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) z.1 z.2*Φ z)=
      (fun z : ℝ × ℝ => highSource δ ξ (physicalData D (δ^2) ξ S) z.1 z.2*Φ z) := by
  funext z
  by_cases hz : Φ z=0
  · simp [hz]
  · rw [highSource_agrees D hδ ξ S hball hr (hsub (subset_tsupport Φ hz)) z.2]

/-- The original physical high source is genuinely integrable against the
arbitrary compact test; extension values outside the domain never enter. -/
theorem physical_source_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {Φ : ℝ × ℝ → ℝ}
    (hΦ : Continuous Φ) (hs : HasCompactSupport Φ) (hsub : tsupport Φ ⊆ cylinder T) :
    Integrable (fun z : ℝ × ℝ => highSource δ ξ (physicalData D (δ^2) ξ S) z.1 z.2*Φ z)
      cylinderMeasure := by
  rw [←source_eq D hδ ξ S hball hr hsub]
  exact ((highSource_continuous δ ξ _).mul hΦ).integrable_of_hasCompactSupport hs.mul_left

/-- The complete actual Green inverse times the general adjoint test is truly
integrable, independently of the weak equality. -/
theorem physical_inverse_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hs : HasCompactSupport Φ) (hsub : tsupport Φ ⊆ cylinder T) :
    Integrable (fun z : ℝ × ℝ =>
      (series T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) z+
       series T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) z)*
       test Φ z) cylinderMeasure := by
  have HC (b : Bool) : ∀k, Continuous (coefficients D hδ ξ S hball (angularFamily b) k) :=
    coefficients_continuous D hδ ξ S hball
      (fun k => (HighWeakTensor.angular_contDiff b ((k:ℝ)+2)).continuous)
  have HB (b : Bool) : ∀k t, t≤T → |coefficients D hδ ξ S hball (angularFamily b) k t|≤2*‖S‖ := by
    intro k t ht
    exact coefficient_bound D hδ ξ S hball hr ht (angularFamily b k)
      (fun θ _ => angular_bound b ((k:ℝ)+2) θ)
  simpa only [add_mul,Pi.add_def] using
    (GeneralWeakSeries.series_test_integrable true (by positivity : 0≤2*‖S‖)
      (HC true) (HB true) hΦ hs hsub).add
    (GeneralWeakSeries.series_test_integrable false (by positivity : 0≤2*‖S‖)
      (HC false) (HB false) hΦ hs hsub)

/-- Actual original-source high PDE for every compact joint C² test within the
interior logarithmic cylinder and angular chart. There is no separation of Φ,
no hypothesized density theorem and no premise equal to the desired PDE. -/
theorem physical_high_weak (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hs : HasCompactSupport Φ)
    (hsub : tsupport Φ ⊆ cylinder T)
    (hchart : tsupport Φ ⊆ {z : ℝ × ℝ | z.2∈Ioo (-Real.pi) Real.pi}) :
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
  rw [source_eq D hδ ξ S hball hr hsub] at E
  exact E

end PDELibNextR12.GeneralWeakPhysical
