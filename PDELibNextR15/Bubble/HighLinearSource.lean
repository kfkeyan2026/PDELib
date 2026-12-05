import PDELibNextR15.Bubble.HighLinearAlgebra

/-!
# Superposition of actual high modes from the original physical source

Original private PDELib R15 proofs by OpenAI Codex, 2026. The chosen ambient
extension is used only on contained circles, where it equals the original source.
The actual improper Green inverse and absolutely convergent Fourier series then
preserve superposition. No linearity of the chosen extension is assumed.
Inherited authorship and private research-use scope are preserved.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR15.HighLinearSource
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR9.LocalHighMode (coefficients coefficients_continuous coefficient_bound)
open PDELibNextR10 HighHalfLine HighHalfSeries HighHalfCartesian
open PDELibNextR11.HighWeakTensor
open PDELibNextR14.PhysicalWeakGeometry

/-- Actual Fourier extraction is linear on every permitted physical circle. -/
theorem angular_superposition (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S Q : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) (a c : ℝ) {k : ℝ → ℝ} (hk : Continuous k) :
    angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ (a • S+c • Q) hball) k t=
      a*angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) k t+
      c*angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ Q hball) k t := by
  have E (θ : ℝ) : extension D (sq_pos_of_pos hδ) ξ (a • S+c • Q) hball
      (circlePoint δ ξ t θ)=
      a*extension D (sq_pos_of_pos hδ) ξ S hball (circlePoint δ ξ t θ)+
      c*extension D (sq_pos_of_pos hδ) ξ Q hball (circlePoint δ ξ t θ) := by
    have hx := circle_inside hδ ξ hr ht θ
    rw [extension_agrees D (sq_pos_of_pos hδ) ξ (a • S+c • Q) hball ⟨_,hx⟩,
      extension_agrees D (sq_pos_of_pos hδ) ξ S hball ⟨_,hx⟩,
      extension_agrees D (sq_pos_of_pos hδ) ξ Q hball ⟨_,hx⟩]
    simp only [WeightedSource.decode,add_apply,smul_apply,smul_eq_mul]
    ring
  have cp : Continuous (fun θ => circlePoint δ ξ t θ) := by unfold circlePoint;fun_prop
  have hs : IntervalIntegrable (fun θ => (δ*Real.exp t)^2*
      extension D (sq_pos_of_pos hδ) ξ S hball (circlePoint δ ξ t θ)*k θ)
      volume 0 (2*Real.pi) :=
    ((continuous_const.mul ((extension D (sq_pos_of_pos hδ) ξ S hball).continuous.comp cp)).mul hk).intervalIntegrable _ _
  have hq : IntervalIntegrable (fun θ => (δ*Real.exp t)^2*
      extension D (sq_pos_of_pos hδ) ξ Q hball (circlePoint δ ξ t θ)*k θ)
      volume 0 (2*Real.pi) :=
    ((continuous_const.mul ((extension D (sq_pos_of_pos hδ) ξ Q hball).continuous.comp cp)).mul hk).intervalIntegrable _ _
  unfold angularSource
  simp_rw [E]
  have A (θ : ℝ) : (δ*Real.exp t)^2*
      (a*extension D (sq_pos_of_pos hδ) ξ S hball (circlePoint δ ξ t θ)+
       c*extension D (sq_pos_of_pos hδ) ξ Q hball (circlePoint δ ξ t θ))*k θ=
      a*((δ*Real.exp t)^2*extension D (sq_pos_of_pos hδ) ξ S hball (circlePoint δ ξ t θ)*k θ)+
      c*((δ*Real.exp t)^2*extension D (sq_pos_of_pos hδ) ξ Q hball (circlePoint δ ξ t θ)*k θ) := by ring
  simp_rw [A]
  rw [intervalIntegral.integral_add (hs.const_mul a) (hq.const_mul c)]
  simp_rw [intervalIntegral.integral_const_mul]
  ring

theorem coefficient_moment (b : Bool) (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (k : ℕ) :
    IntegrableOn (PDELibNextR6.AngularGreen.q ((k:ℝ)+2)*
      coefficients D hδ ξ S hball (angularFamily b) k) (Iic T) :=
  moment_integrable (by positivity : 0<(k:ℝ)+2) (by positivity : 0≤2*‖S‖)
    (coefficients_continuous D hδ ξ S hball
      (fun k => (angular_contDiff b ((k:ℝ)+2)).continuous) k)
    (fun t ht => coefficient_bound D hδ ξ S hball hr ht (angularFamily b k)
      (fun θ _ => angular_bound b ((k:ℝ)+2) θ))

/-- Actual improper modes preserve the physical source combination. -/
theorem mode_superposition (b : Bool) (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S Q : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) (a c : ℝ) (k : ℕ) (θ : ℝ) :
    modeTerm T (coefficients D hδ ξ (a • S+c • Q) hball (angularFamily b)) (angularFamily b) k (t,θ)=
      a*modeTerm T (coefficients D hδ ξ S hball (angularFamily b)) (angularFamily b) k (t,θ)+
      c*modeTerm T (coefficients D hδ ξ Q hball (angularFamily b)) (angularFamily b) k (t,θ) := by
  have H := HighLinearAlgebra.inverse_superposition ht
    (fun s hs => angular_superposition D hδ ξ S Q hball hr hs a c
      (angular_contDiff b ((k:ℝ)+2)).continuous)
    (coefficients_continuous D hδ ξ S hball
      (fun k => (angular_contDiff b ((k:ℝ)+2)).continuous) k)
    (coefficients_continuous D hδ ξ Q hball
      (fun k => (angular_contDiff b ((k:ℝ)+2)).continuous) k)
    (coefficient_moment b D hδ ξ S hball hr k) (coefficient_moment b D hδ ξ Q hball hr k)
  change inverse T ((k:ℝ)+2) (coefficients D hδ ξ (a • S+c • Q) hball (angularFamily b) k) t*angularFamily b k θ=_
  change inverse T ((k:ℝ)+2) (coefficients D hδ ξ (a • S+c • Q) hball (angularFamily b) k) t=
    a*inverse T ((k:ℝ)+2) (coefficients D hδ ξ S hball (angularFamily b) k) t+
    c*inverse T ((k:ℝ)+2) (coefficients D hδ ξ Q hball (angularFamily b) k) t at H
  rw [H]
  unfold modeTerm
  ring

/-- Absolutely convergent actual series, rather than a formal mode sum. -/
theorem series_superposition (b : Bool) (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S Q : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) (a c θ : ℝ) :
    series T (coefficients D hδ ξ (a • S+c • Q) hball (angularFamily b)) (angularFamily b) (t,θ)=
      a*series T (coefficients D hδ ξ S hball (angularFamily b)) (angularFamily b) (t,θ)+
      c*series T (coefficients D hδ ξ Q hball (angularFamily b)) (angularFamily b) (t,θ) := by
  have hs : Summable (fun k => modeTerm T (coefficients D hδ ξ S hball (angularFamily b)) (angularFamily b) k (t,θ)) := (physical_absolute D hδ ξ S hball hr
    (fun k => (angular_contDiff b ((k:ℝ)+2)).continuous)
    (fun k θ => angular_bound b ((k:ℝ)+2) θ) (z:=(t,θ)) ht).of_norm
  have hq : Summable (fun k => modeTerm T (coefficients D hδ ξ Q hball (angularFamily b)) (angularFamily b) k (t,θ)) := (physical_absolute D hδ ξ Q hball hr
    (fun k => (angular_contDiff b ((k:ℝ)+2)).continuous)
    (fun k θ => angular_bound b ((k:ℝ)+2) θ) (z:=(t,θ)) ht).of_norm
  unfold series
  simp_rw [mode_superposition b D hδ ξ S Q hball hr ht a c]
  rw [(hs.mul_left a).tsum_add (hq.mul_left c),tsum_mul_left,tsum_mul_left]

/-- The same actual field remains linear across the center and angular seam. -/
theorem field_superposition (b : Bool) (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S Q : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (a c : ℝ) {x : ℂ}
    (hx : x∈Metric.closedBall ξ (δ*Real.exp T)) :
    field δ ξ T (coefficients D hδ ξ (a • S+c • Q) hball (angularFamily b)) (angularFamily b) x=
      a*field δ ξ T (coefficients D hδ ξ S hball (angularFamily b)) (angularFamily b) x+
      c*field δ ξ T (coefficients D hδ ξ Q hball (angularFamily b)) (angularFamily b) x := by
  by_cases he : x=ξ
  · subst x;simp only [field_center,mul_zero,add_zero]
  · simp only [field_off_center δ ξ T _ _ he]
    have ht := PDELibNextR12.PeriodicCartesian.coordinates_mapsTo hδ ξ
      ⟨hx,by simpa only [mem_singleton_iff] using he⟩
    exact series_superposition b D hδ ξ S Q hball hr ht a c _

theorem highField_superposition (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S Q : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (a c : ℝ) {x : ℂ}
    (hx : x∈Metric.closedBall ξ (δ*Real.exp T)) :
    highField D hδ ξ T (a • S+c • Q) hball x=
      a*highField D hδ ξ T S hball x+c*highField D hδ ξ T Q hball x := by
  unfold highField
  rw [field_superposition true D hδ ξ S Q hball hr a c hx,
    field_superposition false D hδ ξ S Q hball hr a c hx]
  ring

end PDELibNextR15.HighLinearSource
