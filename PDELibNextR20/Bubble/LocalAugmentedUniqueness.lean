import PDELibNextR20.Bubble.LocalDiskUniqueness
import PDELibNextR20.Bubble.LocalPhysicalMoments
import PDELibNextR20.Bubble.ModalInteriorScale
import PDELibNextR20.Bubble.ModalInteriorTranslation
import PDELibNextR20.Bubble.AugmentedSourceFourier

/-!
# Actual three-multiplier classical Dirichlet uniqueness on the physical disk

Original private PDELib R20 proofs by OpenAI Codex, 2026. All three constraints
are actual Cartesian area integrals against the inherited R16 correction
densities. Their modal counterparts are derived by the proved polar/Fubini
transport; the source projections and Fourier ODEs also come from the actual
PDE. The zero-frequency multiplier factor two is retained explicitly.

Only continuity on the closed disk and real C² regularity on its interior are
assumed. No values, regularity or equation outside the disk, no endpoint
derivatives, modal ODEs, modal moments or inverse representation are supplied.
This is classical augmented uniqueness, not a weak regularity theorem or a
general-domain uniform inverse. All inherited authorship is retained.
Private research use; no external publication or transmission.
-/
noncomputable section
open Real Set Metric MeasureTheory
namespace PDELibNextR20.LocalAugmentedUniqueness
open PDELibNextR7.MovingProjection (wholeBubble)
open PDELibNextR16
open PDELibNextR19.ClassicalFourier (coefficient)
open PDELibNextR19.ClassicalFourierBounds (coefficient_bound coefficient_trace)
open AugmentedSourceFourier (augmentation)

/-- The actual augmented Cartesian kernel and all three physical multipliers
vanish under zero boundary trace and the three true area constraints. -/
theorem zero {δ T c₀ c₁ c₂ : ℝ} (hδ : 0<δ)
    (hT : PDELibNextR13.ScaleResolvent.threshold≤T) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (hdu : ContDiffOn ℝ 2 u (ball ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), u x=0)
    (hm₀ : (∫x : ℂ, ScaleWeakData.correctionSource δ ξ x*u x)=0)
    (hm₁ : ∀b : Bool, (∫x : ℂ, TranslationWeakProfile.corrector b δ ξ x*u x)=0)
    (hPDE : ∀x∈ball ξ (δ*Real.exp T), Laplacian.laplacian u x+
      Real.exp (wholeBubble (δ^2) ξ x)*u x=augmentation δ ξ c₀ c₁ c₂ x) :
    c₀=0 ∧ c₁=0 ∧ c₂=0 ∧ ∀x∈closedBall ξ (δ*Real.exp T), u x=0 := by
  have HT : 1≤T := by linarith [PDELibNextR13.ScaleResolvent.threshold_ge_eight]
  obtain ⟨M,hM⟩ := (isCompact_closedBall ξ (δ*Real.exp T)).exists_bound_of_continuousOn hu
  have hb : ∀x∈closedBall ξ (δ*Real.exp T), |u x|≤M :=
    fun x hx => by simpa only [Real.norm_eq_abs] using hM x hx
  have D (b : Bool) (n : ℕ) (t : ℝ) (ht : t<T) :=
    LocalFourierCalculus.coefficient_hasDerivAt hδ ξ ht hdu b n
  have DD (b : Bool) (n : ℕ) (t : ℝ) (ht : t<T) :=
    LocalFourierCalculus.coefficient_equation_on_ball hδ ξ ht hdu b n hPDE
  have C (b : Bool) (n : ℕ) := ContinuousDiskExtension.coefficient_continuousOn hδ ξ hu b n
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
  refine ⟨C₀,C₁,C₂,LocalDiskUniqueness.zero hδ (by linarith) ξ hu hdu htrace ?_⟩
  intro x hx
  simpa only [C₀,C₁,C₂,augmentation,neg_zero,zero_mul,sub_zero] using hPDE x hx

/-- Same actual source, boundary trace and three area moments determine both
the classical solution and its three Cartesian correction multipliers. -/
theorem same_source {δ T c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} (hδ : 0<δ)
    (hT : PDELibNextR13.ScaleResolvent.threshold≤T) (ξ : ℂ) {u v F : ℂ → ℝ}
    (hu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (hv : ContinuousOn v (closedBall ξ (δ*Real.exp T)))
    (hdu : ContDiffOn ℝ 2 u (ball ξ (δ*Real.exp T)))
    (hdv : ContDiffOn ℝ 2 v (ball ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), u x=v x)
    (hm₀ : (∫x : ℂ, ScaleWeakData.correctionSource δ ξ x*u x)=
      ∫x : ℂ, ScaleWeakData.correctionSource δ ξ x*v x)
    (hm₁ : ∀b : Bool, (∫x : ℂ, TranslationWeakProfile.corrector b δ ξ x*u x)=
      ∫x : ℂ, TranslationWeakProfile.corrector b δ ξ x*v x)
    (huPDE : ∀x∈ball ξ (δ*Real.exp T), Laplacian.laplacian u x+
      Real.exp (wholeBubble (δ^2) ξ x)*u x=F x+augmentation δ ξ c₀ c₁ c₂ x)
    (hvPDE : ∀x∈ball ξ (δ*Real.exp T), Laplacian.laplacian v x+
      Real.exp (wholeBubble (δ^2) ξ x)*v x=F x+augmentation δ ξ d₀ d₁ d₂ x) :
    c₀=d₀ ∧ c₁=d₁ ∧ c₂=d₂ ∧ ∀x∈closedBall ξ (δ*Real.exp T), u x=v x := by
  have HT : 1≤T := by linarith [PDELibNextR13.ScaleResolvent.threshold_ge_eight]
  have M₀ : (∫x : ℂ, ScaleWeakData.correctionSource δ ξ x*(u x-v x))=0 := by
    rw [LocalPhysicalMoments.scale_sub hδ HT ξ hu hv,hm₀,sub_self]
  have M₁ (b : Bool) : (∫x : ℂ, TranslationWeakProfile.corrector b δ ξ x*(u x-v x))=0 := by
    rw [LocalPhysicalMoments.translation_sub b hδ HT ξ hu hv,hm₁ b,sub_self]
  have P : ∀x∈ball ξ (δ*Real.exp T), Laplacian.laplacian (fun x => u x-v x) x+
      Real.exp (wholeBubble (δ^2) ξ x)*(u x-v x)=
        augmentation δ ξ (c₀-d₀) (c₁-d₁) (c₂-d₂) x := by
    intro x hx
    change Laplacian.laplacian (u-v) x+Real.exp (wholeBubble (δ^2) ξ x)*(u x-v x)=_
    rw [(hdu.contDiffAt (isOpen_ball.mem_nhds hx)).laplacian_sub
      (hdv.contDiffAt (isOpen_ball.mem_nhds hx)),AugmentedSourceFourier.augmentation_sub]
    linear_combination huPDE x hx-hvPDE x hx
  obtain ⟨C₀,C₁,C₂,U⟩ := zero hδ hT ξ (hu.sub hv) (hdu.sub hdv)
    (fun x hx => sub_eq_zero.mpr (htrace x hx)) M₀ M₁ P
  exact ⟨sub_eq_zero.mp C₀,sub_eq_zero.mp C₁,sub_eq_zero.mp C₂,
    fun x hx => sub_eq_zero.mp (U x hx)⟩

end PDELibNextR20.LocalAugmentedUniqueness
