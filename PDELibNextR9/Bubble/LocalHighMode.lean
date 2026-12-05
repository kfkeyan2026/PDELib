import PDELibNextR9.Bubble.HighModeSeries
import PDELibNextR8.Bubble.LocalFourierSource

/-!
# Actual domain-source high angular channels

Original private PDELib proofs, 2026. This connects the R8 physical weighted
source and its constructed local Tietze extension to the R9 inverse-square
estimate. Every coefficient is the true angular integral of the original
physical source on circles wholly contained in the domain. The inverse remains
on a finite logarithmic interval; no global Fourier PDE reconstruction is claimed.
-/
noncomputable section
open Set Real MeasureTheory Filter
namespace PDELibNextR9.LocalHighMode
open PDELibNextR7.MovingProjection PDELibNextR7.PhysicalSourceNorm
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR6.AngularGreen

/-- A scale-independent pointwise bound on the actual radial source profile. -/
theorem profile_le_one (t : ℝ) : profile t ≤ 1 := by
  by_cases ht : t≤0
  · exact (profile_le_exp_two t).trans (Real.exp_le_one_iff.mpr (by linarith))
  · exact (profile_le_exp_neg t).trans (Real.exp_le_one_iff.mpr (by linarith))

/-- The true angular source is uniformly bounded in frequency, with no
assumed decay of Fourier coefficients. -/
theorem coefficient_bound (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) (k : ℝ → ℝ)
    (hk : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi), |k θ|≤1) :
    |angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) k t|≤2*‖S‖ := by
  exact (angular_bound D hδ ξ S hball hr ht k hk).trans
    ((mul_le_mul_of_nonneg_left (profile_le_one t) (by positivity)).trans_eq (mul_one _))

/-- Actual higher-mode ODE, with original physical Fourier coefficient on the
right, rather than an unspecified forcing or an assumed inverse. -/
theorem equation (D : Domain) {δ r n L T t : ℝ} (hδ : 0<δ) (hn : 1<n) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) {k : ℝ → ℝ} (hk : Continuous k) :
    let v := PDELibNextR6.AngularGreen.inverse L T n
      (angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) k)
    deriv (deriv v) t+(2*PDELibBubble.Jacobi.p t-n^2)*v t =
      angularSource δ ξ (physicalData D (δ^2) ξ S) k t := by
  exact (PDELibNextR6.AngularGreen.right_inverse hn L T t
    (angularSource_continuous δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball).continuous hk)).trans
    (angular_agrees D hδ ξ S hball hr ht k)

/-- Every actual high channel gains n^-2 in the original weighted source norm. -/
theorem inverse_bound (D : Domain) {δ r n L T t : ℝ} (hδ : 0<δ) (hn : 2≤n) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hLt : L≤t) (htT : t≤T) {k : ℝ → ℝ}
    (hk : Continuous k) (hk1 : ∀ θ ∈ Icc (0:ℝ) (2*Real.pi), |k θ|≤1) :
    |PDELibNextR6.AngularGreen.inverse L T n
      (angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) k) t|
        ≤ 24*‖S‖/n^2 := by
  have H := HighModeBounds.inverse_sup_bound hn hLt htT (by positivity : 0≤2*‖S‖)
    (angularSource_continuous δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball).continuous hk)
    (fun s hs => coefficient_bound D hδ ξ S hball hr hs.2 k hk1)
  exact H.trans_eq (by ring)

/-- All coefficients are actual angular integrals of a single physical source. -/
def coefficients (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (angular : ℕ → ℝ → ℝ) (k : ℕ) : ℝ → ℝ :=
  angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) (angular k)

theorem coefficients_continuous (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    {angular : ℕ → ℝ → ℝ} (hac : ∀ k, Continuous (angular k)) (k : ℕ) :
    Continuous (coefficients D hδ ξ S hball angular k) :=
  angularSource_continuous δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball).continuous (hac k)

/-- A true domain-defined source produces a uniformly convergent series of
actual higher Green channels. This is convergence of values, not of Laplacians. -/
theorem series_uniform (D : Domain) {δ r L T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {angular : ℕ → ℝ → ℝ}
    (hac : ∀ k, Continuous (angular k)) (ha : ∀ k θ, |angular k θ|≤1) :
    TendstoUniformlyOn (fun N z => ∑ k∈Finset.range N,
      HighModeSeries.modeTerm L T (coefficients D hδ ξ S hball angular) angular k z)
      (HighModeSeries.modeSeries L T (coefficients D hδ ξ S hball angular) angular)
      atTop (HighModeSeries.slab L T) :=
  HighModeSeries.modeSeries_uniform (by positivity : 0≤2*‖S‖)
    (coefficients_continuous D hδ ξ S hball hac)
    (fun k t ht => coefficient_bound D hδ ξ S hball hr ht.2 (angular k) (fun θ _ => ha k θ)) ha

theorem series_continuousOn (D : Domain) {δ r L T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {angular : ℕ → ℝ → ℝ}
    (hac : ∀ k, Continuous (angular k)) (ha : ∀ k θ, |angular k θ|≤1) :
    ContinuousOn
      (HighModeSeries.modeSeries L T (coefficients D hδ ξ S hball angular) angular)
      (HighModeSeries.slab L T) :=
  HighModeSeries.modeSeries_continuousOn (by positivity : 0≤2*‖S‖)
    (coefficients_continuous D hδ ξ S hball hac)
    (fun k t ht => coefficient_bound D hδ ξ S hball hr ht.2 (angular k) (fun θ _ => ha k θ)) ha hac

theorem series_absolute (D : Domain) {δ r L T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {angular : ℕ → ℝ → ℝ}
    (hac : ∀ k, Continuous (angular k)) (ha : ∀ k θ, |angular k θ|≤1)
    {z : ℝ × ℝ} (hz : z∈HighModeSeries.slab L T) :
    Summable (fun k => ‖HighModeSeries.modeTerm L T
      (coefficients D hδ ξ S hball angular) angular k z‖) :=
  HighModeSeries.summable_norm_modeTerm (by positivity : 0≤2*‖S‖)
    (coefficients_continuous D hδ ξ S hball hac)
    (fun k t ht => coefficient_bound D hδ ξ S hball hr ht.2 (angular k) (fun θ _ => ha k θ)) ha hz

end PDELibNextR9.LocalHighMode
