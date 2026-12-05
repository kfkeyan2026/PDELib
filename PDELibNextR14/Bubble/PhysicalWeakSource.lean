import PDELibNextR14.Bubble.PhysicalWeakArea

/-!
# Original-domain source in the actual Cartesian area pairing

Original private PDELib R14 proofs by OpenAI Codex, 2026. The ambient continuous
extension used in change of variables is eliminated on the actual supported
physical disk. No continuity across the original domain boundary is assumed.
Retain inherited PDELib/Mathlib author and private research scope notices.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR14.PhysicalWeakSource
open PDELibNextR14.PhysicalWeakGeometry PDELibNextR14.PhysicalWeakArea
open PDELibNextR13.PolarDifferential
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR11.PhysicalWeakSource

/-- The physical Cartesian high source agrees with the original domain source
on every permitted punctured circle, independently of the chosen extension. -/
theorem source_agrees (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {x : ℂ} (hx : x≠ξ)
    (hxdisk : x∈Metric.closedBall ξ (δ*Real.exp T)) :
    cartesianSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) x=
      cartesianSource δ ξ (physicalData D (δ^2) ξ S) x := by
  have ht : logRadius δ ξ x≤T :=
    PDELibNextR12.PeriodicCartesian.coordinates_mapsTo hδ ξ
      ⟨hxdisk,by simpa only [mem_singleton_iff] using hx⟩
  have hxball : x∈Metric.closedBall ξ r := Metric.closedBall_subset_closedBall hr hxdisk
  unfold cartesianSource
  rw [extension_agrees D (sq_pos_of_pos hδ) ξ S hball ⟨x,hxball⟩,
    physicalData_inside D (δ^2) ξ S (hball hxball),
    angular_agrees D hδ ξ S hball hr ht (fun _ => 1),
    angular_agrees D hδ ξ S hball hr ht Real.cos,
    angular_agrees D hδ ξ S hball hr ht Real.sin]

/-- Equality of the entire Cartesian pairing density, not only equality of
angular coefficients or an almost-everywhere assertion left to the caller. -/
theorem density_eq (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hξ : ξ∉tsupport f)
    (hfdisk : tsupport f ⊆ Metric.closedBall ξ (δ*Real.exp T)) :
    (fun x => cartesianSource δ ξ (physicalData D (δ^2) ξ S) x*f x)=
      fun x => cartesianSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) x*f x := by
  funext x
  by_cases hf : f x=0
  · simp only [hf,mul_zero]
  · have hx := subset_tsupport f hf
    rw [source_agrees D hδ ξ S hball hr (fun he => hξ (he ▸ hx)) (hfdisk hx)]

/-- The actual original-source pairing is integrable in Cartesian volume. -/
theorem physical_source_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) (hξ : ξ∉tsupport f)
    (hfdisk : tsupport f ⊆ Metric.closedBall ξ (δ*Real.exp T)) :
    Integrable (fun x : ℂ => cartesianSource δ ξ (physicalData D (δ^2) ξ S) x*f x) := by
  rw [density_eq D hδ ξ S hball hr hξ hfdisk]
  exact source_integrable hδ ξ _ hf hs hξ

/-- Exact Cartesian-to-cylinder source pairing with the original domain
source, including all radii where the test is nonzero. -/
theorem physical_source_area (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) (hξ : ξ∉tsupport f)
    (hfdisk : tsupport f ⊆ Metric.closedBall ξ (δ*Real.exp T)) :
    (∫x : ℂ, cartesianSource δ ξ (physicalData D (δ^2) ξ S) x*f x)=
      ∫t : ℝ, ∫θ in Ioo (-Real.pi) Real.pi,
        highSource δ ξ (physicalData D (δ^2) ξ S) t θ*f (point δ ξ t θ) := by
  rw [density_eq D hδ ξ S hball hr hξ hfdisk,
    source_area_tfirst hδ ξ _ hf hs hξ]
  apply integral_congr_ae
  filter_upwards [] with t
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  dsimp only
  by_cases hz : f (point δ ξ t θ)=0
  · simp only [hz,mul_zero]
  · have hd := hfdisk (subset_tsupport f hz)
    simp only [Metric.mem_closedBall,dist_eq_norm,point_distance hδ] at hd
    have ht : t≤T := Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hδ).mp hd)
    rw [PDELibNextR11.PhysicalWeakTensor.highSource_agrees D hδ ξ S hball hr ht θ]

end PDELibNextR14.PhysicalWeakSource
