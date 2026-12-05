import PDELibNextR21.Bubble.FullWeakData
import PDELibNextR21.Bubble.WeakAugmentedUniqueness

/-!
# Identification of the actual full-mode continuous weak inverse

Original private PDELib R21 proof, 2026, implementation /root. The R16
constructed field, multipliers and uniform estimate are identified among all
continuous weak candidates by the new reverse weak-equation bridge. The disk,
whole-bubble potential and original weighted source space remain explicit;
this is not a projected-bubble inverse on an arbitrary noncircular domain.
Retain prior authorship, provenance and personal research-use restrictions.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR21.FullWeakIdentification
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 LocalFourierSource
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16 FullLinear
open PDELibNextR20.AugmentedSourceFourier
open WeakFourierEquation

/-- The original weighted source determines the constructed full weak field
and all three actual multipliers. Its uniform estimate therefore holds for
every continuous weak candidate with the actual zero trace and area moments. -/
theorem unique (D : Domain) {δ r T c₀ c₁ c₂ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) {u : ℂ → ℝ}
    (hu : ContinuousOn u (Metric.closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈Metric.sphere ξ (δ*Real.exp T), u x=0)
    (hm₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*u x)=0)
    (hm₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*u x)=0)
    (hPDE : WeakEquation δ ξ T u (fun x => physicalData D (δ^2) ξ S x+
      augmentation δ ξ c₀ c₁ c₂ x)) :
    c₀=PDELibNextR13.ScaleDomain.multiplier D hδ ξ S hball T ∧
    c₁=PDELibNextR11.TranslationDomain.multiplier D hδ ξ S hball T Real.cos ∧
    c₂=PDELibNextR11.TranslationDomain.multiplier D hδ ξ S hball T Real.sin ∧
    ∀x∈Metric.closedBall ξ (δ*Real.exp T),
      u x = fullField D hδ ξ T S hball x ∧ ‖u x‖ ≤ inverseConstant * ‖S‖ := by
  obtain ⟨h₀,h₁,h₂,hEq⟩ := WeakAugmentedUniqueness.same_source hδ hT ξ hu
    (fullField_continuousOn D hδ ξ S hball hr)
    (FullWeakData.source_continuousOn D hδ ξ S hball hr)
    (fun x hx => (htrace x hx).trans (FullWeakData.trace D hδ ξ S hball hr hT x hx).symm)
    (hm₀.trans (FullWeakData.scale_moment D hδ ξ S hball hr hT).symm)
    (fun b => (hm₁ b).trans (FullWeakData.translation_moment b D hδ ξ S hball hr hT).symm)
    hPDE (FullWeakData.weak D hδ ξ S hball hr)
  refine ⟨h₀,h₁,h₂,fun x hx => ⟨hEq x hx,?_⟩⟩
  rw [hEq x hx]
  exact FullWeakData.bound D hδ ξ S hball hr hT hx

end PDELibNextR21.FullWeakIdentification
