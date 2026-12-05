import PDELibNextR16.Bubble.FullWeak
import PDELibNextR16.Bubble.FullMoments
import PDELibNextR20.Bubble.AugmentedSourceFourier
import PDELibNextR21.Bubble.WeakFourierEquation

/-!
# The constructed full weak inverse in the actual uniqueness interface

Original private PDELib R21 proofs, 2026, implementation /root. This connects
the R16 constructed infinite-mode field and its three constructed multipliers
to the actual physical weak equation, boundary and Cartesian moment interface.
No existence, orthogonality or source continuity is supplied as an extra
hypothesis. Prior PDELib and Mathlib authorship is retained; personal research
use only, with inherited source notices unchanged.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR21.FullWeakData
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 LocalFourierSource
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16 FullLinear
open PDELibNextR20.AugmentedSourceFourier
open WeakFourierEquation

theorem source_continuousOn (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) :
    ContinuousOn (physicalData D (δ^2) ξ S) (Metric.closedBall ξ (δ*Real.exp T)) := by
  apply (LocalFourierSource.extension D (sq_pos_of_pos hδ) ξ S hball).continuous.continuousOn.congr
  intro x hx
  have H := Metric.closedBall_subset_closedBall hr hx
  rw [physicalData_inside D (δ^2) ξ S (hball H),
    LocalFourierSource.extension_agrees D (sq_pos_of_pos hδ) ξ S hball ⟨x,H⟩]

theorem correctedSource_eq (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) :
    FullWeak.correctedSource D hδ ξ T S hball = fun x => physicalData D (δ^2) ξ S x+
      augmentation δ ξ
        (PDELibNextR13.ScaleDomain.multiplier D hδ ξ S hball T)
        (PDELibNextR11.TranslationDomain.multiplier D hδ ξ S hball T Real.cos)
        (PDELibNextR11.TranslationDomain.multiplier D hδ ξ S hball T Real.sin) x := by
  funext x
  simp only [FullWeak.correctedSource,augmentation]
  ring

theorem weak (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) :
    WeakEquation δ ξ T (fullField D hδ ξ T S hball)
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ
        (PDELibNextR13.ScaleDomain.multiplier D hδ ξ S hball T)
        (PDELibNextR11.TranslationDomain.multiplier D hδ ξ S hball T Real.cos)
        (PDELibNextR11.TranslationDomain.multiplier D hδ ξ S hball T Real.sin) x) := by
  rw [←correctedSource_eq D hδ ξ T S hball]
  intro φ hφ hc hs
  exact FullWeak.physical_weak D hδ ξ S hball hr hφ hc hs

theorem trace (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) :
    ∀ x∈Metric.sphere ξ (δ*Real.exp T), fullField D hδ ξ T S hball x=0 := by
  intro x hx
  have hx' : x∈Metric.closedBall ξ (δ*Real.exp T) := Metric.sphere_subset_closedBall hx
  have hn : ‖x-ξ‖=δ*Real.exp T := by simpa [Metric.mem_sphere,dist_eq_norm] using hx
  exact solutionOperator_trace D hδ ξ hball hr hT S ⟨x,hx'⟩ hn

theorem scale_moment (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) :
    (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*fullField D hδ ξ T S hball x)=0 := by
  exact FullMoments.scale_zero D hδ hT ξ S hball hr

theorem translation_moment (b : Bool) (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) :
    (∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*fullField D hδ ξ T S hball x)=0 :=
  FullMoments.translation_zero b D hδ hT ξ S hball hr

theorem bound (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    {x : ℂ} (hx : x∈Metric.closedBall ξ (δ*Real.exp T)) :
    ‖fullField D hδ ξ T S hball x‖ ≤ inverseConstant*‖S‖ := by
  have H := (solutionOperator D hδ ξ hball hr hT S).norm_coe_le_norm ⟨x,hx⟩
  exact H.trans (((solutionOperator D hδ ξ hball hr hT).le_opNorm S).trans
    (mul_le_mul_of_nonneg_right (solutionOperator_norm D hδ ξ hball hr hT) (norm_nonneg S)))

end PDELibNextR21.FullWeakData
