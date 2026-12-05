import PDELibNextR10.Bubble.HighHalfLine
import PDELibNextR9.Bubble.HighModeSeries
import PDELibNextR9.Bubble.LocalHighMode

/-!
# Genuine high-mode series on the whole inward logarithmic cylinder

Original private PDELib R10 proofs, 2026. Reuses the R9 summable majorant and
actual domain-source angular extraction, and the newly constructed improper
high-channel inverse. No finite inner radial endpoint remains. These theorems
prove convergence of values and the individual channel ODEs, not interchange of
second derivatives or completion of the global multidimensional PDE inverse.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR10.HighHalfSeries
open PDELibNextR10.HighHalfLine
open PDELibNextR9.HighModeSeries (cosineMode sineMode cosineMode_bound sineMode_bound
  cosineMode_continuous sineMode_continuous summable_majorant)

def cylinder (T : ℝ) : Set (ℝ × ℝ) := {z | z.1≤T}

def modeTerm (T : ℝ) (g angular : ℕ → ℝ → ℝ) (k : ℕ) (z : ℝ × ℝ) : ℝ :=
  inverse T ((k:ℝ)+2) (g k) z.1 * angular k z.2

def series (T : ℝ) (g angular : ℕ → ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑' k, modeTerm T g angular k z

theorem modeTerm_continuous (T : ℝ) {g angular : ℕ → ℝ → ℝ}
    (hg : ∀ k, Continuous (g k)) (hac : ∀ k, Continuous (angular k)) (k : ℕ) :
    Continuous (modeTerm T g angular k) :=
  ((inverse_continuous T ((k:ℝ)+2) (hg k)).comp continuous_fst).mul
    ((hac k).comp continuous_snd)

theorem modeTerm_bound {T M : ℝ} {g angular : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t≤T → |g k t|≤M) (ha : ∀ k θ, |angular k θ|≤1)
    (k : ℕ) {z : ℝ × ℝ} (hz : z∈cylinder T) :
    ‖modeTerm T g angular k z‖≤12*M/((k:ℝ)+2)^2 := by
  rw [Real.norm_eq_abs,modeTerm,abs_mul]
  have H := inverse_bound (n:=(k:ℝ)+2)
    (by have := Nat.cast_nonneg (α:=ℝ) k; linarith) hz hM (hg k) (hb k)
  calc
    _ ≤ |inverse T ((k:ℝ)+2) (g k) z.1| * 1 :=
      mul_le_mul_of_nonneg_left (ha k z.2) (abs_nonneg _)
    _ ≤ 12*M/((k:ℝ)+2)^2 := by simpa only [mul_one] using H

theorem summable_norm {T M : ℝ} {g angular : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t≤T → |g k t|≤M) (ha : ∀ k θ, |angular k θ|≤1)
    {z : ℝ × ℝ} (hz : z∈cylinder T) :
    Summable (fun k => ‖modeTerm T g angular k z‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => modeTerm_bound hM hg hb ha k hz) (summable_majorant M)

theorem summable_terms {T M : ℝ} {g angular : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t≤T → |g k t|≤M) (ha : ∀ k θ, |angular k θ|≤1)
    {z : ℝ × ℝ} (hz : z∈cylinder T) : Summable (fun k => modeTerm T g angular k z) :=
  (summable_norm hM hg hb ha hz).of_norm

/-- Actual improper inverse modes have a uniform bound on the entire cylinder. -/
theorem series_bound {T M : ℝ} {g angular : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t≤T → |g k t|≤M) (ha : ∀ k θ, |angular k θ|≤1)
    {z : ℝ × ℝ} (hz : z∈cylinder T) :
    ‖series T g angular z‖≤∑' k : ℕ, 12*M/((k:ℝ)+2)^2 := by
  have H := summable_norm hM hg hb ha hz
  exact (norm_tsum_le_tsum_norm H).trans
    (H.tsum_le_tsum (fun k => modeTerm_bound hM hg hb ha k hz) (summable_majorant M))

/-- Uniform convergence includes arbitrarily negative logarithmic radii. -/
theorem series_uniform {T M : ℝ} {g angular : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t≤T → |g k t|≤M) (ha : ∀ k θ, |angular k θ|≤1) :
    TendstoUniformlyOn (fun N z => ∑ k∈Finset.range N, modeTerm T g angular k z)
      (series T g angular) atTop (cylinder T) :=
  tendstoUniformlyOn_tsum_nat (summable_majorant M) (fun k _ hz => modeTerm_bound hM hg hb ha k hz)

theorem series_continuousOn {T M : ℝ} {g angular : ℕ → ℝ → ℝ}
    (hM : 0≤M) (hg : ∀ k, Continuous (g k))
    (hb : ∀ k t, t≤T → |g k t|≤M) (ha : ∀ k θ, |angular k θ|≤1)
    (hac : ∀ k, Continuous (angular k)) :
    ContinuousOn (series T g angular) (cylinder T) :=
  continuousOn_tsum (fun k => (modeTerm_continuous T hg hac k).continuousOn)
    (summable_majorant M) (fun k _ hz => modeTerm_bound hM hg hb ha k hz)

theorem outer_trace (T : ℝ) (g angular : ℕ → ℝ → ℝ) (θ : ℝ) :
    series T g angular (T,θ)=0 := by
  have H (k : ℕ) : modeTerm T g angular k (T,θ)=0 := by
    rw [modeTerm,trace (by have := Nat.cast_nonneg (α:=ℝ) k; linarith : 1<(k:ℝ)+2),zero_mul]
  simp only [series,H,tsum_zero]

open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR9.LocalHighMode (coefficients coefficients_continuous coefficient_bound)

/-- The improper high channel solves the ODE with the original domain-defined
physical Fourier coefficient on every permitted inner circle. -/
theorem physical_equation (D : Domain) {δ r n T t : ℝ} (hδ : 0<δ) (hn : 1<n) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) {angular : ℕ → ℝ → ℝ}
    (hac : ∀ k, Continuous (angular k)) (k : ℕ) :
    let v := inverse T n (coefficients D hδ ξ S hball angular k)
    deriv (deriv v) t+(2*PDELibBubble.Jacobi.p t-n^2)*v t=
      angularSource δ ξ (physicalData D (δ^2) ξ S) (angular k) t :=
  (right_inverse hn T t (coefficients_continuous D hδ ξ S hball hac k)).trans
    (angular_agrees D hδ ξ S hball hr ht (angular k))

/-- All physical high coefficients obey the same summable halfline inverse
bound, without any finite inner cutoff. -/
theorem physical_bound (D : Domain) {δ r n T t : ℝ} (hδ : 0<δ) (hn : 2≤n) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) {angular : ℕ → ℝ → ℝ}
    (hac : ∀ k, Continuous (angular k)) (ha : ∀ k θ, |angular k θ|≤1) (k : ℕ) :
    |inverse T n (coefficients D hδ ξ S hball angular k) t|≤24*‖S‖/n^2 := by
  have H := inverse_bound hn ht (by positivity : 0≤2*‖S‖)
    (coefficients_continuous D hδ ξ S hball hac k)
    (fun s hs => coefficient_bound D hδ ξ S hball hr hs (angular k) (fun θ _ => ha k θ))
  exact H.trans_eq (by ring)

/-- One actual physical source produces an absolutely convergent higher-mode
series throughout the entire inward cylinder. -/
theorem physical_absolute (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {angular : ℕ → ℝ → ℝ}
    (hac : ∀ k, Continuous (angular k)) (ha : ∀ k θ, |angular k θ|≤1)
    {z : ℝ × ℝ} (hz : z∈cylinder T) :
    Summable (fun k => ‖modeTerm T (coefficients D hδ ξ S hball angular) angular k z‖) :=
  summable_norm (by positivity : 0≤2*‖S‖) (coefficients_continuous D hδ ξ S hball hac)
    (fun k t ht => coefficient_bound D hδ ξ S hball hr ht (angular k) (fun θ _ => ha k θ)) ha hz

theorem physical_uniform (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {angular : ℕ → ℝ → ℝ}
    (hac : ∀ k, Continuous (angular k)) (ha : ∀ k θ, |angular k θ|≤1) :
    TendstoUniformlyOn (fun N z => ∑ k∈Finset.range N,
      modeTerm T (coefficients D hδ ξ S hball angular) angular k z)
      (series T (coefficients D hδ ξ S hball angular) angular) atTop (cylinder T) :=
  series_uniform (by positivity : 0≤2*‖S‖) (coefficients_continuous D hδ ξ S hball hac)
    (fun k t ht => coefficient_bound D hδ ξ S hball hr ht (angular k) (fun θ _ => ha k θ)) ha

theorem physical_continuousOn (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {angular : ℕ → ℝ → ℝ}
    (hac : ∀ k, Continuous (angular k)) (ha : ∀ k θ, |angular k θ|≤1) :
    ContinuousOn (series T (coefficients D hδ ξ S hball angular) angular) (cylinder T) :=
  series_continuousOn (by positivity : 0≤2*‖S‖) (coefficients_continuous D hδ ξ S hball hac)
    (fun k t ht => coefficient_bound D hδ ξ S hball hr ht (angular k) (fun θ _ => ha k θ)) ha hac

end PDELibNextR10.HighHalfSeries
