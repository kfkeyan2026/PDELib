import PDELibNextR21.Bubble.WeakDiskUniqueness
import PDELibNextR21.Bubble.WeakODELocal
import PDELibNextR20.Bubble.LocalPhysicalMoments
import PDELibNextR20.Bubble.ModalInteriorScale
import PDELibNextR20.Bubble.ModalInteriorTranslation
import PDELibNextR20.Bubble.AugmentedSourceFourier

/-!
# Actual three-multiplier weak Dirichlet kernel on the physical disk

Original private PDELib R21 proofs, 2026; implementation: weak_augmented_r21.
The actual Cartesian weak equation and three real area moments imply vanishing
of the field and all three physical multipliers. Only continuity on the closed
disk is assumed: actual annular tests and the proved one-dimensional weak
regularity bridge derive every modal ODE. No physical C² regularity, modal
constraints or inverse representation are supplied as assumptions.
Reuses R20 actual source projections, area transports and modal uniqueness;
all prior authorship and private-source notices remain. Personal research use.
-/
noncomputable section
open Real Set Metric MeasureTheory
open scoped ContDiff
namespace PDELibNextR21.WeakAugmentedKernel
open PDELibNextR16
open PDELibNextR19.ClassicalFourier (coefficient)
open PDELibNextR19.ClassicalFourierCalculus
open PDELibNextR19.ClassicalFourierBounds (coefficient_bound coefficient_trace)
open PDELibNextR20
open AugmentedSourceFourier (augmentation)
open WeakFourierEquation (WeakEquation)

/-- The actual augmented Cartesian kernel and all three physical multipliers
vanish under zero boundary trace and the three true area constraints. -/
theorem zero {δ T c₀ c₁ c₂ : ℝ} (hδ : 0<δ)
    (hT : PDELibNextR13.ScaleResolvent.threshold≤T) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), u x=0)
    (hm₀ : (∫x : ℂ, ScaleWeakData.correctionSource δ ξ x*u x)=0)
    (hm₁ : ∀b : Bool, (∫x : ℂ, TranslationWeakProfile.corrector b δ ξ x*u x)=0)
    (hPDE : WeakEquation δ ξ T u (augmentation δ ξ c₀ c₁ c₂)) :
    c₀=0 ∧ c₁=0 ∧ c₂=0 ∧ ∀x∈closedBall ξ (δ*Real.exp T), u x=0 := by
  have HT : 1≤T := by linarith [PDELibNextR13.ScaleResolvent.threshold_ge_eight]
  obtain ⟨M,hM⟩ := (isCompact_closedBall ξ (δ*Real.exp T)).exists_bound_of_continuousOn hu
  have hb : ∀x∈closedBall ξ (δ*Real.exp T), |u x|≤M :=
    fun x hx => by simpa only [Real.norm_eq_abs] using hM x hx
  have C (b : Bool) (n : ℕ) := ContinuousDiskExtension.coefficient_continuousOn hδ ξ hu b n
  let F := augmentation δ ξ c₀ c₁ c₂
  have CF : Continuous F := AugmentedSourceFourier.augmentation_continuous hδ ξ c₀ c₁ c₂
  have cp : Continuous PDELibBubble.Jacobi.p := by
    unfold PDELibBubble.Jacobi.p
    exact continuous_const.sub (PDELibBubble.Jacobi.cz.pow 2)
  let L (b : Bool) (n : ℕ) (t : ℝ) :=
    ((n:ℝ)^2-2*PDELibBubble.Jacobi.p t)*coefficient δ ξ u b n t+
      PDELibNextR8.FourierSource.angularSource δ ξ F (trig b n) t
  have CL (b : Bool) (n : ℕ) : ContinuousOn (L b n) (Iic T) :=
    (((continuous_const.sub (continuous_const.mul cp)).continuousOn).mul (C b n)).add
      (PDELibNextR8.FourierSource.angularSource_continuous δ ξ CF
        (trig_contDiff b n (m:=0)).continuous).continuousOn
  have W (b : Bool) (n : ℕ) :
      WeakODEConvolution.WeakSecondOn (coefficient δ ξ u b n) (L b n) T := by
    intro η hη hc hs
    exact WeakFourierLocal.second hδ ξ hu CF.continuousOn hPDE hη hc hs b n
  have D (b : Bool) (n : ℕ) (t : ℝ) (ht : t<T) :=
    WeakODELocal.hasDerivAt (C b n) (CL b n) (W b n) ht
  have DD (b : Bool) (n : ℕ) (t : ℝ) (ht : t<T) :
      HasDerivAt (deriv (coefficient δ ξ u b n))
        (((n:ℝ)^2-2*PDELibBubble.Jacobi.p t)*coefficient δ ξ u b n t+
          PDELibNextR8.FourierSource.angularSource δ ξ F (trig b n) t) t :=
    WeakODELocal.hasSecondDerivAt (C b n) (CL b n) (W b n) ht
  have B (b : Bool) (n : ℕ) (t : ℝ) (ht : t≤T) := coefficient_bound hδ ξ hb b n ht
  have Z (b : Bool) (n : ℕ) := coefficient_trace hδ ξ htrace b n
  have M₀ := (LocalPhysicalMoments.scale_zero_iff hδ HT ξ hu).mp hm₀
  have E₀ : ∀t<T, HasDerivAt (deriv (coefficient δ ξ u true 0))
      (-2*PDELibBubble.Jacobi.p t*coefficient δ ξ u true 0 t-
        (2*c₀)*PDELibNextR12.ScaleSource.source t) t := by
    intro t ht
    have H := DD true 0 t ht
    rw [AugmentedSourceFourier.mean_projection hδ] at H
    convert H using 1
    norm_num
    ring
  have R₀ := ModalInteriorScale.augmented_zero hT (C true 0) (D true 0) E₀
    (B true 0) (Z true 0) M₀
  have C₀ : c₀=0 := by linarith [R₀.1]
  have R₁ (b : Bool) : (if b then c₁ else c₂)=0 := by
    have M₁ := (LocalPhysicalMoments.translation_zero_iff b hδ HT ξ hu).mp (hm₁ b)
    have E₁ : ∀t<T, HasDerivAt (deriv (coefficient δ ξ u b 1))
        ((1-2*PDELibBubble.Jacobi.p t)*coefficient δ ξ u b 1 t-
          (if b then c₁ else c₂)*PDELibNextR7.TranslationCutoff.source t) t := by
      intro t ht
      have H := DD b 1 t ht
      rw [AugmentedSourceFourier.first_projection hδ] at H
      convert H using 1
      norm_num
      ring
    exact (ModalInteriorTranslation.augmented_zero HT (C b 1) (D b 1) E₁
      (B b 1) (Z b 1) M₁).1
  have C₁ : c₁=0 := by simpa using R₁ true
  have C₂ : c₂=0 := by simpa using R₁ false
  refine ⟨C₀,C₁,C₂,WeakDiskUniqueness.zero hδ (by linarith) ξ hu htrace ?_⟩
  have A : augmentation δ ξ c₀ c₁ c₂ = fun _ => 0 := by
    funext x
    simp only [augmentation,C₀,C₁,C₂,neg_zero,zero_mul,sub_zero]
  simpa only [A] using hPDE

end PDELibNextR21.WeakAugmentedKernel
