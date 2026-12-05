import PDELibNextR21.Bubble.WeakAugmentedKernel
import PDELibNextR21.Bubble.WeakEquationAlgebra

/-!
# Three physical multipliers and a continuous weak solution are determined

Original private PDELib R21 proof, 2026; implementation: weak_augmented_r21.
Uses actual weak equations, original boundary traces and original Cartesian
area moments. The forcing is continuous on the closed disk, explicitly ensuring
legitimate subtraction of its compact-test integrals. This is needed for the
weak API: an unrestricted Bochner integral defaults to zero when nonintegrable.
No physical C² or mode equations are assumed. Inherited authors remain credited;
for the commissioning researcher's personal scientific use, not publication.
-/
noncomputable section
open Real Set Metric MeasureTheory
namespace PDELibNextR21.WeakAugmentedUniqueness
open PDELibNextR16
open PDELibNextR20
open AugmentedSourceFourier (augmentation)
open WeakFourierEquation (WeakEquation)

/-- Same actual source, boundary trace and three area moments determine both
the continuous weak solution and its three Cartesian correction multipliers. -/
theorem same_source {δ T c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} (hδ : 0<δ)
    (hT : PDELibNextR13.ScaleResolvent.threshold≤T) (ξ : ℂ) {u v F : ℂ → ℝ}
    (hu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (hv : ContinuousOn v (closedBall ξ (δ*Real.exp T)))
    (hF : ContinuousOn F (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), u x=v x)
    (hm₀ : (∫x : ℂ, ScaleWeakData.correctionSource δ ξ x*u x)=
      ∫x : ℂ, ScaleWeakData.correctionSource δ ξ x*v x)
    (hm₁ : ∀b : Bool, (∫x : ℂ, TranslationWeakProfile.corrector b δ ξ x*u x)=
      ∫x : ℂ, TranslationWeakProfile.corrector b δ ξ x*v x)
    (huPDE : WeakEquation δ ξ T u (fun x => F x+augmentation δ ξ c₀ c₁ c₂ x))
    (hvPDE : WeakEquation δ ξ T v (fun x => F x+augmentation δ ξ d₀ d₁ d₂ x)) :
    c₀=d₀ ∧ c₁=d₁ ∧ c₂=d₂ ∧ ∀x∈closedBall ξ (δ*Real.exp T), u x=v x := by
  have HT : 1≤T := by linarith [PDELibNextR13.ScaleResolvent.threshold_ge_eight]
  have M₀ : (∫x : ℂ, ScaleWeakData.correctionSource δ ξ x*(u x-v x))=0 := by
    rw [LocalPhysicalMoments.scale_sub hδ HT ξ hu hv,hm₀,sub_self]
  have M₁ (b : Bool) : (∫x : ℂ, TranslationWeakProfile.corrector b δ ξ x*(u x-v x))=0 := by
    rw [LocalPhysicalMoments.translation_sub b hδ HT ξ hu hv,hm₁ b,sub_self]
  have P := WeakEquationAlgebra.sub hδ ξ hu hv
    (hF.add (AugmentedSourceFourier.augmentation_continuous hδ ξ c₀ c₁ c₂).continuousOn)
    (hF.add (AugmentedSourceFourier.augmentation_continuous hδ ξ d₀ d₁ d₂).continuousOn)
    huPDE hvPDE
  have E : (fun x => (F x+augmentation δ ξ c₀ c₁ c₂ x)-
      (F x+augmentation δ ξ d₀ d₁ d₂ x)) =
      augmentation δ ξ (c₀-d₀) (c₁-d₁) (c₂-d₂) := by
    funext x
    rw [AugmentedSourceFourier.augmentation_sub]
    ring
  simp only [Pi.add_apply] at P
  rw [E] at P
  obtain ⟨C₀,C₁,C₂,U⟩ := WeakAugmentedKernel.zero hδ hT ξ (hu.sub hv)
    (fun x hx => sub_eq_zero.mpr (htrace x hx)) M₀ M₁ P
  exact ⟨sub_eq_zero.mp C₀,sub_eq_zero.mp C₁,sub_eq_zero.mp C₂,
    fun x hx => sub_eq_zero.mp (U x hx)⟩

end PDELibNextR21.WeakAugmentedUniqueness
