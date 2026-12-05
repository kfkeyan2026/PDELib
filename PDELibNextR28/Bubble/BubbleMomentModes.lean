import PDELibNextR11.Bubble.PhysicalJacobi
import PDELibNextR12.Bubble.PhysicalScaleMoments
import PDELibNextR20.Bubble.PhysicalMomentTransport

/-!
# Actual three-mode physical Gram matrix and compact interior basis

Original private PDELib R28 proofs by OpenAI Codex (contributor bubble_moments_r28).
The modes are the genuine inherited normalized scale and center derivatives
of the Liouville bubble. Their moment weights use the inherited annular cutoff.
The diagonal planar Gram integrals are computed from R11--R12, not postulated.
The larger continuous radial cutoff is one on the entire moment support and
zero outside twice its radius. This is a C0 basis, not a claimed C2 Jacobi
kernel or a solution of the original linearized PDE.
Preserve inherited PDELib / Mathlib credits. Private research use only.
-/
noncomputable section
open Real Set MeasureTheory Metric
namespace PDELibNextR28.BubbleMomentModes
open PDELibNextR7.TranslationGreen (w)
open PDELibNextR10.PhysicalOrthogonality (cutoffWeight)
open PDELibNextR10.PhysicalSupport
open PDELibNextR11.PhysicalTranslations (dipole dot)
open PDELibNextR12.PhysicalScale (mode)

/-- The scale, first center, and second center modes, in that order. -/
def jacobi (δ : ℝ) (ξ : ℂ) (i : Fin 3) (x : ℂ) : ℝ :=
  ![mode δ (x-ξ),dipole δ w 1 (x-ξ),dipole δ w Complex.I (x-ξ)] i

def weight (δ : ℝ) (ξ : ℂ) (i : Fin 3) (x : ℂ) : ℝ :=
  cutoffWeight δ (x-ξ) * jacobi δ ξ i x

def gram (i : Fin 3) : ℝ :=
  ![2*Real.pi*PDELibNextR12.ScaleSource.gram,
    Real.pi*PDELibNextR7.TranslationCutoff.gram,
    Real.pi*PDELibNextR7.TranslationCutoff.gram] i

theorem gram_pos (i : Fin 3) : 0 < gram i := by
  have hs := PDELibNextR12.ScaleSource.gram_pos
  have ht := PDELibNextR7.TranslationCutoff.gram_pos
  fin_cases i
  · change 0<2*Real.pi*PDELibNextR12.ScaleSource.gram; positivity
  · change 0<Real.pi*PDELibNextR7.TranslationCutoff.gram; positivity
  · change 0<Real.pi*PDELibNextR7.TranslationCutoff.gram; positivity

theorem dipole_continuous {δ : ℝ} (hδ : 0<δ) (a : ℂ) :
    Continuous (dipole δ w a) := by
  change Continuous (fun x : ℂ => dipole δ w a x)
  simp_rw [PDELibNextR11.PhysicalJacobi.dipole_rational hδ]
  apply Continuous.div (f:=fun x : ℂ => 2*δ*dot a x)
    (g:=fun x : ℂ => δ^2+‖x‖^2)
  · unfold dot; fun_prop
  · fun_prop
  · intro x; positivity

theorem jacobi_continuous {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    Continuous (jacobi δ ξ i) := by
  fin_cases i
  · exact (PDELibNextR12.PhysicalScale.mode_continuous hδ).comp
      (continuous_id.sub continuous_const)
  · exact (dipole_continuous hδ 1).comp (continuous_id.sub continuous_const)
  · exact (dipole_continuous hδ Complex.I).comp (continuous_id.sub continuous_const)

theorem weight_continuous {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    Continuous (weight δ ξ i) :=
  ((cutoffWeight_continuous hδ).comp (continuous_id.sub continuous_const)).mul
    (jacobi_continuous hδ ξ i)

theorem weight_outer {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) {x : ℂ}
    (hx : δ*Real.exp 1 ≤ ‖x-ξ‖) : weight δ ξ i x = 0 := by
  simp only [weight,cutoffWeight_outer hδ hx,zero_mul]

theorem weight_compact {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    HasCompactSupport (weight δ ξ i) := by
  apply HasCompactSupport.intro (isCompact_closedBall ξ (δ*Real.exp 1))
  intro x hx
  apply weight_outer hδ ξ i
  exact (lt_of_not_ge (by simpa only [mem_closedBall,dist_eq_norm] using hx)).le

theorem product_integrable {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i j : Fin 3) :
    Integrable (fun x => weight δ ξ i x * jacobi δ ξ j x) :=
  PDELibNextR20.PhysicalMomentBase.product_integrable
    (weight_continuous hδ ξ i) (weight_compact hδ ξ i) (jacobi_continuous hδ ξ j)

private theorem scale_gram {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    (∫ x : ℂ, cutoffWeight δ (x-ξ)*mode δ (x-ξ)*mode δ (x-ξ)) =
      2*Real.pi*PDELibNextR12.ScaleSource.gram := by
  rw [integral_sub_right_eq_self (μ:=volume)
    (fun y : ℂ => cutoffWeight δ y*mode δ y*mode δ y) ξ]
  have E : (fun x : ℂ => cutoffWeight δ x*mode δ x*mode δ x) =
      PDELibNextR12.PhysicalScaleMoments.density δ PDELibBubble.Jacobi.z := by
    funext x
    by_cases hx : x=0
    · subst x; simp [PDELibNextR12.PhysicalScaleMoments.density]
    · rw [PDELibNextR12.PhysicalScaleMoments.density,
        ←PDELibNextR12.PhysicalScale.mode_log hδ hx]
  rw [E,PDELibNextR12.PhysicalScaleMoments.area_pairing hδ]
  congr 1
  unfold PDELibNextR12.PhysicalScaleMoments.pairing PDELibNextR12.ScaleSource.gram
  congr 1
  funext t
  simp only [Pi.mul_apply]
  ring

private theorem scale_translation {δ : ℝ} (hδ : 0<δ) (ξ a : ℂ) :
    (∫ x : ℂ, cutoffWeight δ (x-ξ)*mode δ (x-ξ)*dipole δ w a (x-ξ))=0 := by
  change (∫ x, PDELibNextR12.PhysicalScaleMoments.mixedDensity δ w a (x-ξ))=0
  rw [integral_sub_right_eq_self (μ:=volume),
    PDELibNextR12.PhysicalScaleMoments.mixed_area_zero hδ]

private theorem translation_gram {δ : ℝ} (hδ : 0<δ) (ξ a b : ℂ) :
    (∫ x : ℂ, cutoffWeight δ (x-ξ)*dipole δ w a (x-ξ)*dipole δ w b (x-ξ)) =
      Real.pi*dot a b*PDELibNextR7.TranslationCutoff.gram := by
  change (∫ x, PDELibNextR11.PhysicalTranslations.density δ w a b (x-ξ))=_
  rw [PDELibNextR11.PhysicalTranslations.area_pairing_center hδ]
  congr 1
  unfold PDELibNextR9.OrthogonalKernel.pairing PDELibNextR7.TranslationCutoff.gram
  congr 1
  funext t
  simp only [Pi.mul_apply]
  ring

/-- The exact physical matrix is diagonal with three strictly positive constants. -/
theorem actual_gram {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i j : Fin 3) :
    (∫ x, weight δ ξ i x * jacobi δ ξ j x) = if i=j then gram i else 0 := by
  fin_cases i <;> fin_cases j
  · exact scale_gram hδ ξ
  · simpa [weight,jacobi] using scale_translation hδ ξ 1
  · simpa [weight,jacobi] using scale_translation hδ ξ Complex.I
  · change (∫ x, cutoffWeight δ (x-ξ)*dipole δ w 1 (x-ξ)*mode δ (x-ξ))=0
    simp_rw [show ∀ x, cutoffWeight δ (x-ξ)*dipole δ w 1 (x-ξ)*mode δ (x-ξ)=
      cutoffWeight δ (x-ξ)*mode δ (x-ξ)*dipole δ w 1 (x-ξ) by intro x; ring]
    simpa using scale_translation hδ ξ 1
  · simpa [weight,jacobi,gram,dot] using translation_gram hδ ξ 1 1
  · simpa [weight,jacobi,gram,dot] using translation_gram hδ ξ 1 Complex.I
  · change (∫ x, cutoffWeight δ (x-ξ)*dipole δ w Complex.I (x-ξ)*mode δ (x-ξ))=0
    simp_rw [show ∀ x, cutoffWeight δ (x-ξ)*dipole δ w Complex.I (x-ξ)*mode δ (x-ξ)=
      cutoffWeight δ (x-ξ)*mode δ (x-ξ)*dipole δ w Complex.I (x-ξ) by intro x; ring]
    simpa using scale_translation hδ ξ Complex.I
  · simpa [weight,jacobi,gram,dot] using translation_gram hδ ξ Complex.I 1
  · simpa [weight,jacobi,gram,dot] using translation_gram hδ ξ Complex.I Complex.I

/-- A continuous interior cutoff; no artificial smoothness claim is made. -/
def cutoff (δ : ℝ) (ξ x : ℂ) : ℝ :=
  max 0 (min 1 ((2*(δ*Real.exp 1)-‖x-ξ‖)/(δ*Real.exp 1)))

theorem cutoff_continuous (δ : ℝ) (ξ : ℂ) : Continuous (cutoff δ ξ) := by
  unfold cutoff; fun_prop

theorem cutoff_bounds (δ : ℝ) (ξ x : ℂ) : 0≤cutoff δ ξ x ∧ cutoff δ ξ x≤1 := by
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem cutoff_one {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {x : ℂ}
    (hx : ‖x-ξ‖≤δ*Real.exp 1) : cutoff δ ξ x=1 := by
  have hR : 0<δ*Real.exp 1 := mul_pos hδ (Real.exp_pos _)
  have H : 1≤(2*(δ*Real.exp 1)-‖x-ξ‖)/(δ*Real.exp 1) := by
    apply (le_div_iff₀ hR).mpr; linarith
  simp only [cutoff,min_eq_left H,max_eq_right (by norm_num : (0:ℝ)≤1)]

theorem cutoff_zero {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {x : ℂ}
    (hx : 2*(δ*Real.exp 1)≤‖x-ξ‖) : cutoff δ ξ x=0 := by
  have H : (2*(δ*Real.exp 1)-‖x-ξ‖)/(δ*Real.exp 1)≤0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  exact max_eq_left ((min_le_right _ _).trans H)

def basis (δ : ℝ) (ξ : ℂ) (i : Fin 3) (x : ℂ) : ℝ :=
  cutoff δ ξ x * jacobi δ ξ i x

theorem basis_continuous {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    Continuous (basis δ ξ i) :=
  (cutoff_continuous δ ξ).mul (jacobi_continuous hδ ξ i)

theorem basis_zero {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) {x : ℂ}
    (hx : 2*(δ*Real.exp 1)≤‖x-ξ‖) : basis δ ξ i x=0 := by
  simp only [basis,cutoff_zero hδ ξ hx,zero_mul]

theorem weight_basis {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i j : Fin 3) (x : ℂ) :
    weight δ ξ i x*basis δ ξ j x=weight δ ξ i x*jacobi δ ξ j x := by
  by_cases hx : ‖x-ξ‖≤δ*Real.exp 1
  · simp only [basis,cutoff_one hδ ξ hx,one_mul]
  · simp only [weight_outer hδ ξ i (le_of_not_ge hx),zero_mul]

theorem basis_gram {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i j : Fin 3) :
    (∫ x, weight δ ξ i x*basis δ ξ j x) = if i=j then gram i else 0 := by
  simp_rw [weight_basis hδ]
  exact actual_gram hδ ξ i j

end PDELibNextR28.BubbleMomentModes
