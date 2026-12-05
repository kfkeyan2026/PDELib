import PDELibNextR11.Bubble.PhysicalWeakSource

/-!
# The actual physical high inverse satisfies the tensor-test PDE

Original private PDELib R11 proofs, 2026. This closes the source-identification
step: the same physical source supplies every Fourier coefficient and the right
side of the weak equation. The result is on an interior logarithmic cylinder,
for C² compact tensor tests in one angular chart. It does not assert removal of
the physical center, arbitrary-test density, or a full general-domain inverse.
Inherited PDELib and Mathlib authors and provenance are retained for private use.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR11.PhysicalWeakTensor
open HighWeakTensor HighWeakSeries PhysicalWeakSource
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR10.HighHalfSeries
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR9.LocalHighMode (coefficients coefficients_continuous coefficient_bound)

/-- The whole high-source pairing series, with radial integrals exposed. -/
theorem source_pairings {δ T M : ℝ} (ξ : ℂ) (F : C(ℂ,ℝ))
    (hM : 0≤M) (hb : ∀b k t, t≤T → |angularSource δ ξ F (angularFamily b k) t|≤M)
    {η ψ : ℝ → ℝ} (hη : Continuous η) (hψ : ContDiff ℝ 2 ψ)
    (hsη : HasCompactSupport η) (hsψ : HasCompactSupport ψ)
    (hsub : tsupport η ⊆ Iic T) (hchart : tsupport ψ ⊆ Ioo (-Real.pi) Real.pi) :
    HasSum (fun k : ℕ =>
      (∫t : ℝ, angularSource δ ξ F (angularFamily true k) t*η t)*
        (∫θ : ℝ, angularFamily true k θ*ψ θ)+
      (∫t : ℝ, angularSource δ ξ F (angularFamily false k) t*η t)*
        (∫θ : ℝ, angularFamily false k θ*ψ θ))
      (∫z : ℝ × ℝ, highSource δ ξ F z.1 z.2*ψ z.2*η z.1 ∂cylinderMeasure) := by
  have H := radial_hasSum ξ F hM hb hη hψ hsη hsψ hsub hchart
  have I (b : Bool) (k : ℕ) :
      Integrable (fun t : ℝ => angularSource δ ξ F (angularFamily b k) t*η t) :=
    ((angularSource_continuous δ ξ F.continuous
      (angular_contDiff b ((k:ℝ)+2)).continuous).mul hη).integrable_of_hasCompactSupport hsη.mul_left
  convert H using 1
  · funext k
    symm
    calc
      _ = ∫t : ℝ,
          (angularSource δ ξ F (angularFamily true k) t*η t)*
            (∫θ : ℝ, angularFamily true k θ*ψ θ)+
          (angularSource δ ξ F (angularFamily false k) t*η t)*
            (∫θ : ℝ, angularFamily false k θ*ψ θ) := by
        congr 1;funext t;dsimp [testedMode];ring
      _ = _ := by
        rw [integral_add ((I true k).mul_const _) ((I false k).mul_const _)]
        simp only [integral_mul_const]
  · rw [integral_prod _ (source_test_integrable δ ξ F hη hψ.continuous hsη hsψ)]
    simp_rw [integral_mul_const]

/-- Pointwise equality of the high-source expressions on every permitted
circle. The angular coefficients and the pointwise value all use the actual
domain source, so no extension values enter the eventual equation. -/
theorem highSource_agrees (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) (θ : ℝ) :
    highSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) t θ =
      highSource δ ξ (physicalData D (δ^2) ξ S) t θ := by
  have hi := circle_inside hδ ξ hr ht θ
  unfold highSource
  rw [extension_agrees D (sq_pos_of_pos hδ) ξ S hball ⟨_,hi⟩,
    physicalData_inside D (δ^2) ξ S (hball hi),
    angular_agrees D hδ ξ S hball hr ht (fun _ => 1),
    angular_agrees D hδ ξ S hball hr ht Real.cos,
    angular_agrees D hδ ξ S hball hr ht Real.sin]

private theorem tested_source_eq (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {η ψ : ℝ → ℝ} (hsub : tsupport η ⊆ Iic T) :
    (fun z : ℝ × ℝ => highSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) z.1 z.2*ψ z.2*η z.1)=
      (fun z : ℝ × ℝ => highSource δ ξ (physicalData D (δ^2) ξ S) z.1 z.2*ψ z.2*η z.1) := by
  funext z
  by_cases hz : η z.1=0
  · simp [hz]
  · rw [highSource_agrees D hδ ξ S hball hr (hsub (subset_tsupport η hz)) z.2]

/-- The physical high source against the tensor test is genuinely integrable. -/
theorem physical_source_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {η ψ : ℝ → ℝ} (hη : Continuous η) (hψ : Continuous ψ)
    (hsη : HasCompactSupport η) (hsψ : HasCompactSupport ψ) (hsub : tsupport η ⊆ Iic T) :
    Integrable (fun z : ℝ × ℝ => highSource δ ξ (physicalData D (δ^2) ξ S) z.1 z.2*ψ z.2*η z.1)
      cylinderMeasure := by
  rw [←tested_source_eq D hδ ξ S hball hr hsub]
  exact source_test_integrable δ ξ _ hη hψ hsη hsψ

/-- The actual synthesized inverse against the adjoint test is integrable. -/
theorem physical_inverse_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {η ψ : ℝ → ℝ}
    (hη : ContDiff ℝ 2 η) (hψ : ContDiff ℝ 2 ψ)
    (hsη : HasCompactSupport η) (hsψ : HasCompactSupport ψ) (hsub : tsupport η ⊆ Iic T) :
    Integrable (fun z : ℝ × ℝ =>
      (series T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) z+
       series T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) z)*
       tensorTest η ψ z) cylinderMeasure := by
  have HC (b : Bool) : ∀k, Continuous (coefficients D hδ ξ S hball (angularFamily b) k) :=
    coefficients_continuous D hδ ξ S hball (fun k => (angular_contDiff b ((k:ℝ)+2)).continuous)
  have HB (b : Bool) : ∀k t, t≤T → |coefficients D hδ ξ S hball (angularFamily b) k t|≤2*‖S‖ := by
    intro k t ht
    exact coefficient_bound D hδ ξ S hball hr ht (angularFamily b k)
      (fun θ _ => angular_bound b ((k:ℝ)+2) θ)
  convert
    (series_test_integrable true (by positivity : 0≤2*‖S‖) (HC true) (HB true)
      hη hψ hsη hsψ hsub).add
    (series_test_integrable false (by positivity : 0≤2*‖S‖) (HC false) (HB false)
      hη hψ hsη hsψ hsub) using 1
  funext z
  exact add_mul _ _ _

/-- The actual infinite cosine+sine high Green inverse solves the actual
physical high-source PDE on compact chart tensor tests. The mean and both first
harmonics are removed explicitly by `highSource`; no source reconstruction,
right-inverse, or desired weak identity is assumed. -/
theorem physical_high_weak (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {η ψ : ℝ → ℝ}
    (hη : ContDiff ℝ 2 η) (hψ : ContDiff ℝ 2 ψ)
    (hsη : HasCompactSupport η) (hsψ : HasCompactSupport ψ)
    (hsub : tsupport η ⊆ Iic T) (hchart : tsupport ψ ⊆ Ioo (-Real.pi) Real.pi) :
    (∫z : ℝ × ℝ,
      (series T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) z+
       series T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) z)*
       tensorTest η ψ z ∂cylinderMeasure) =
    (∫z : ℝ × ℝ, highSource δ ξ (physicalData D (δ^2) ξ S) z.1 z.2*ψ z.2*η z.1
      ∂cylinderMeasure) := by
  let F := extension D (sq_pos_of_pos hδ) ξ S hball
  have HC (b : Bool) : ∀k, Continuous (coefficients D hδ ξ S hball (angularFamily b) k) :=
    coefficients_continuous D hδ ξ S hball (fun k => (angular_contDiff b ((k:ℝ)+2)).continuous)
  have HB (b : Bool) : ∀k t, t≤T → |angularSource δ ξ F (angularFamily b k) t|≤2*‖S‖ := by
    intro k t ht
    exact coefficient_bound D hδ ξ S hball hr ht (angularFamily b k)
      (fun θ _ => angular_bound b ((k:ℝ)+2) θ)
  have L := both_series_weak (T:=T) (by positivity : 0≤2*‖S‖) (HC true) (HC false)
    (HB true) (HB false) hη hψ hsη hsψ hsub
  have R := source_pairings ξ F (by positivity : 0≤2*‖S‖) HB
    hη.continuous hψ hsη hsψ hsub hchart
  have E := L.unique R
  rw [tested_source_eq D hδ ξ S hball hr hsub] at E
  exact E

end PDELibNextR11.PhysicalWeakTensor
