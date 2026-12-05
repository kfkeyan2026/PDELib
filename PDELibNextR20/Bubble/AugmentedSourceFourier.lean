import PDELibNextR20.Bubble.AugmentedSourceFourierTrig
import PDELibNextR16.Bubble.ScaleWeakData
import PDELibNextR16.Bubble.TranslationWeakProfile

/-!
# Actual Fourier projections of the three Cartesian correction densities

Original private PDELib R20 proofs by OpenAI Codex, 2026. Uses the exact R16
annular sources, including their continuous zero value at the centre and
their proved radius-squared pullback. The trigonometric integrals are proved
in AugmentedSourceFourierTrig; no coefficient identity is an input.
The source convention is the inherited 1/π integral, so the constant mode
has factor two, whereas either first harmonic has factor one. All inherited
PDELib and Mathlib authorship is retained. Personal research use only;
no external publication or transmission.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR20.AugmentedSourceFourier
open PDELibNextR8.FourierSource
open PDELibNextR13.PolarDifferential
open PDELibNextR19.ClassicalFourierCalculus (trig trig_contDiff)
open PDELibNextR16
open AugmentedSourceFourierTrig

/-- Actual scale density: its Fourier source is exactly twice the scale source
in the zero cosine channel and zero in all other channels. -/
theorem scale_projection {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (b : Bool) (n : ℕ) (t : ℝ) :
    angularSource δ ξ (ScaleWeakData.correctionSource δ ξ) (trig b n) t =
      if b=true ∧ n=0 then 2*PDELibNextR12.ScaleSource.source t else 0 := by
  have E (θ : ℝ) : (δ*Real.exp t)^2*
      ScaleWeakData.correctionSource δ ξ (circlePoint δ ξ t θ)=
      PDELibNextR12.ScaleSource.source t := by
    simpa only [point_eq_circlePoint] using ScaleWeakData.correctionSource_pullback hδ ξ t θ
  unfold angularSource
  simp_rw [E]
  rw [intervalIntegral.integral_const_mul,integral_trig]
  split_ifs
  · field_simp
  · simp

/-- Actual translation density: the matching first harmonic has exactly the
inherited cutoff source, and every other actual Fourier source is zero. -/
theorem translation_projection (c : Bool) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (b : Bool) (n : ℕ) (t : ℝ) :
    angularSource δ ξ (TranslationWeakProfile.corrector c δ ξ) (trig b n) t =
      if c=b ∧ n=1 then PDELibNextR7.TranslationCutoff.source t else 0 := by
  have E (θ : ℝ) : (δ*Real.exp t)^2*
      TranslationWeakProfile.corrector c δ ξ (circlePoint δ ξ t θ)=
      PDELibNextR7.TranslationCutoff.source t*trig c 1 θ := by
    simpa only [point_eq_circlePoint,PDELibNextR11.HighWeakTensor.angular,trig,Nat.cast_one]
      using TranslationWeakProfile.corrector_pullback c hδ ξ t θ
  unfold angularSource
  simp_rw [E,mul_assoc]
  rw [intervalIntegral.integral_const_mul,integral_trig_one_mul]
  split_ifs
  · field_simp
  · simp

/-- The actual signed three-source correction in the Cartesian PDE. -/
def augmentation (δ : ℝ) (ξ : ℂ) (c₀ c₁ c₂ : ℝ) (x : ℂ) : ℝ :=
  -c₀*ScaleWeakData.correctionSource δ ξ x-
    c₁*TranslationWeakProfile.corrector true δ ξ x-
    c₂*TranslationWeakProfile.corrector false δ ξ x

@[simp] theorem augmentation_center (δ : ℝ) (ξ : ℂ) (c₀ c₁ c₂ : ℝ) :
    augmentation δ ξ c₀ c₁ c₂ ξ=0 := by simp [augmentation]

/-- The actual physical correction depends linearly on its three coefficients. -/
theorem augmentation_sub (δ : ℝ) (ξ : ℂ) (c₀ c₁ c₂ d₀ d₁ d₂ : ℝ) (x : ℂ) :
    augmentation δ ξ (c₀-d₀) (c₁-d₁) (c₂-d₂) x=
      augmentation δ ξ c₀ c₁ c₂ x-augmentation δ ξ d₀ d₁ d₂ x := by
  unfold augmentation
  ring

theorem augmentation_continuous {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (c₀ c₁ c₂ : ℝ) :
    Continuous (augmentation δ ξ c₀ c₁ c₂) :=
  ((continuous_const.mul (ScaleWeakData.correctionSource_continuous hδ ξ)).sub
    (continuous_const.mul (TranslationWeakProfile.corrector_continuous true hδ ξ))).sub
    (continuous_const.mul (TranslationWeakProfile.corrector_continuous false hδ ξ))

/-- Linearity is justified by integrability of the actual continuous densities. -/
theorem augmentation_projection_linear {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (c₀ c₁ c₂ : ℝ) (b : Bool) (n : ℕ) (t : ℝ) :
    angularSource δ ξ (augmentation δ ξ c₀ c₁ c₂) (trig b n) t =
      -c₀*angularSource δ ξ (ScaleWeakData.correctionSource δ ξ) (trig b n) t-
       c₁*angularSource δ ξ (TranslationWeakProfile.corrector true δ ξ) (trig b n) t-
       c₂*angularSource δ ξ (TranslationWeakProfile.corrector false δ ξ) (trig b n) t := by
  let P := fun (F : ℂ → ℝ) θ => (δ*Real.exp t)^2*F (circlePoint δ ξ t θ)*trig b n θ
  have I {F : ℂ → ℝ} (hF : Continuous F) : IntervalIntegrable (P F) volume 0 (2*Real.pi) := by
    apply Continuous.intervalIntegrable
    exact (continuous_const.mul (hF.comp (by unfold circlePoint;fun_prop))).mul
      (trig_contDiff b n (m:=0)).continuous
  have I₀ := (I (ScaleWeakData.correctionSource_continuous hδ ξ)).const_mul (-c₀)
  have I₁ := (I (TranslationWeakProfile.corrector_continuous true hδ ξ)).const_mul c₁
  have I₂ := (I (TranslationWeakProfile.corrector_continuous false hδ ξ)).const_mul c₂
  have E : P (augmentation δ ξ c₀ c₁ c₂)=fun θ =>
      -c₀*P (ScaleWeakData.correctionSource δ ξ) θ-
       c₁*P (TranslationWeakProfile.corrector true δ ξ) θ-
       c₂*P (TranslationWeakProfile.corrector false δ ξ) θ := by
    funext θ
    dsimp [P,augmentation]
    ring
  change (1/Real.pi)*(∫θ in (0:ℝ)..2*Real.pi, P (augmentation δ ξ c₀ c₁ c₂) θ)=_
  rw [E,intervalIntegral.integral_sub (I₀.sub I₁) I₂,
    intervalIntegral.integral_sub I₀ I₁]
  simp only [intervalIntegral.integral_const_mul]
  unfold angularSource
  dsimp only [P]
  ring

/-- Exact all-frequency coefficients of the actual Cartesian augmentation. -/
theorem augmentation_projection {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (c₀ c₁ c₂ : ℝ) (b : Bool) (n : ℕ) (t : ℝ) :
    angularSource δ ξ (augmentation δ ξ c₀ c₁ c₂) (trig b n) t =
      (if b=true ∧ n=0 then -(2*c₀)*PDELibNextR12.ScaleSource.source t else 0)-
      (if n=1 then (if b then c₁ else c₂)*PDELibNextR7.TranslationCutoff.source t else 0) := by
  rw [augmentation_projection_linear hδ,scale_projection hδ,
    translation_projection true hδ,translation_projection false hδ]
  cases b <;> by_cases hn : n=0 <;> by_cases h1 : n=1 <;> simp [hn,h1] <;> ring

/-- The actual mean forcing carries twice the physical scale multiplier. -/
theorem mean_projection {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (c₀ c₁ c₂ t : ℝ) :
    angularSource δ ξ (augmentation δ ξ c₀ c₁ c₂) (trig true 0) t =
      -(2*c₀)*PDELibNextR12.ScaleSource.source t := by
  simpa using augmentation_projection hδ ξ c₀ c₁ c₂ true 0 t

/-- Either actual first harmonic sees only its corresponding physical multiplier. -/
theorem first_projection {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (c₀ c₁ c₂ : ℝ)
    (b : Bool) (t : ℝ) :
    angularSource δ ξ (augmentation δ ξ c₀ c₁ c₂) (trig b 1) t =
      -(if b then c₁ else c₂)*PDELibNextR7.TranslationCutoff.source t := by
  simpa using augmentation_projection hδ ξ c₀ c₁ c₂ b 1 t

/-- The actual three correction densities do not force any high angular channel. -/
theorem high_projection {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (c₀ c₁ c₂ : ℝ)
    (b : Bool) {n : ℕ} (hn : 2≤n) (t : ℝ) :
    angularSource δ ξ (augmentation δ ξ c₀ c₁ c₂) (trig b n) t=0 := by
  have h0 : n≠0 := by omega
  have h1 : n≠1 := by omega
  simp only [augmentation_projection hδ, h0, h1, and_false, ite_false, sub_zero]

end PDELibNextR20.AugmentedSourceFourier
