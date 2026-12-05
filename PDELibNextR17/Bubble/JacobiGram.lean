import PDELibNextR12.Bubble.PhysicalScaleMoments
import PDELibNextR16.Bubble.TranslationCartesian

/-!
# The actual three physical Jacobi modes and their nonsingular Gram matrix

Original private PDELib R17 implementation by OpenAI Codex /gram_r17.
The entries are actual planar volume integrals with the inherited annular
cutoff; every density is proved integrable. Their scale-independent diagonal
values follow from the established polar area formulas, not a Gram hypothesis.
Mathlib and all inherited authorship and personal research-use notices remain.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR17.JacobiGram
open PDELibNextR10.PhysicalOrthogonality (cutoffWeight)
open PDELibNextR10.PhysicalSupport (cutoffWeight_continuous cutoffWeight_outer)
open PDELibNextR11.PhysicalTranslations (dipole dot)
open PDELibNextR7.TranslationGreen (w)

/-- Scale, real translation and imaginary translation, with their true center values. -/
def mode (i : Fin 3) (δ : ℝ) (ξ x : ℂ) : ℝ :=
  if i=0 then PDELibNextR12.PhysicalScale.mode δ (x-ξ)
  else if i=1 then dipole δ w 1 (x-ξ) else dipole δ w Complex.I (x-ξ)

/-- The actual three annular physical moment weights. -/
def weight (i : Fin 3) (δ : ℝ) (ξ x : ℂ) : ℝ :=
  cutoffWeight δ (x-ξ)*mode i δ ξ x

/-- The explicitly computed diagonal, independent of scale and center. -/
def gram (i : Fin 3) : ℝ :=
  if i=0 then (2*Real.pi)*PDELibNextR12.ScaleSource.gram
  else Real.pi*PDELibNextR7.TranslationCutoff.gram

theorem gram_pos (i : Fin 3) : 0<gram i := by
  unfold gram
  split_ifs
  · exact mul_pos (mul_pos (by norm_num) Real.pi_pos) PDELibNextR12.ScaleSource.gram_pos
  · exact mul_pos Real.pi_pos PDELibNextR7.TranslationCutoff.gram_pos

theorem dipole_continuous {δ : ℝ} (hδ : 0<δ) (ξ a : ℂ) :
    Continuous (fun x : ℂ => dipole δ w a (x-ξ)) := by
  simp_rw [PDELibNextR11.PhysicalJacobi.dipole_rational hδ]
  have hn : Continuous (fun x : ℂ => 2*δ*dot a (x-ξ)) := by
    unfold dot
    fun_prop
  have hd : Continuous (fun x : ℂ => δ^2+‖x-ξ‖^2) := by fun_prop
  exact hn.div hd (fun x => by positivity)

theorem mode_continuous (i : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    Continuous (mode i δ ξ) := by
  unfold mode
  split_ifs
  · exact (PDELibNextR12.PhysicalScale.mode_continuous hδ).comp (by fun_prop)
  · exact dipole_continuous hδ ξ 1
  · exact dipole_continuous hδ ξ Complex.I

theorem mode_abs_le (i : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ x : ℂ) :
    |mode i δ ξ x|≤1 := by
  unfold mode
  split_ifs
  · exact PDELibNextR12.PhysicalScale.mode_abs_le hδ (x-ξ)
  · have H := PDELibNextR16.TranslationCartesian.component_bound true δ ξ w x
    rw [PDELibNextR16.TranslationCartesian.component_eq_dipole] at H
    exact H.trans (PDELibNextR7.TranslationGreen.abs_w _)
  · have H := PDELibNextR16.TranslationCartesian.component_bound false δ ξ w x
    rw [PDELibNextR16.TranslationCartesian.component_eq_dipole] at H
    exact H.trans (PDELibNextR7.TranslationGreen.abs_w _)

@[simp] theorem mode_center (i : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    mode i δ ξ ξ=if i=0 then -1 else 0 := by
  simp [mode,PDELibNextR12.PhysicalScale.mode_zero hδ,dipole]

theorem weight_continuous (i : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    Continuous (weight i δ ξ) :=
  ((cutoffWeight_continuous hδ).comp (by fun_prop)).mul (mode_continuous i hδ ξ)

@[simp] theorem weight_center (i : Fin 3) (δ : ℝ) (ξ : ℂ) : weight i δ ξ ξ=0 := by
  simp [weight]

theorem weight_outer (i : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {x : ℂ}
    (hx : δ*Real.exp 1≤‖x-ξ‖) : weight i δ ξ x=0 := by
  simp [weight,cutoffWeight_outer hδ hx]

theorem weight_support (i : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    Function.support (weight i δ ξ)⊆Metric.closedBall ξ (δ*Real.exp 1) := by
  intro x hx
  by_contra H
  have hn : δ*Real.exp 1≤‖x-ξ‖ :=
    (by simpa only [mem_closedBall,dist_eq_norm,not_le] using H : δ*Real.exp 1<‖x-ξ‖).le
  exact hx (weight_outer i hδ ξ hn)

theorem weight_tsupport (i : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    tsupport (weight i δ ξ)⊆Metric.closedBall ξ (δ*Real.exp 1) :=
  closure_minimal (weight_support i hδ ξ) isClosed_closedBall

theorem weight_compactSupport (i : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    HasCompactSupport (weight i δ ξ) :=
  (isCompact_closedBall ξ (δ*Real.exp 1)).of_isClosed_subset isClosed_closure (weight_tsupport i hδ ξ)

theorem weight_integrable (i : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    Integrable (weight i δ ξ) :=
  (weight_continuous i hδ ξ).integrable_of_hasCompactSupport (weight_compactSupport i hδ ξ)

/-- Every Gram entry is genuinely integrable before evaluating it. -/
theorem density_integrable (i j : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    Integrable (fun x : ℂ => weight i δ ξ x*mode j δ ξ x) :=
  ((weight_continuous i hδ ξ).mul (mode_continuous j hδ ξ)).integrable_of_hasCompactSupport
    (weight_compactSupport i hδ ξ).mul_right

private theorem scale_pairing {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    (∫x : ℂ,cutoffWeight δ (x-ξ)*PDELibNextR12.PhysicalScale.mode δ (x-ξ)*
      PDELibNextR12.PhysicalScale.mode δ (x-ξ))=
      (2*Real.pi)*PDELibNextR12.ScaleSource.gram := by
  have E : (fun x : ℂ => cutoffWeight δ (x-ξ)*PDELibNextR12.PhysicalScale.mode δ (x-ξ)*
      PDELibNextR12.PhysicalScale.mode δ (x-ξ))=
      fun x : ℂ => PDELibNextR12.PhysicalScaleMoments.density δ PDELibBubble.Jacobi.z (x-ξ) := by
    funext x
    by_cases hx : x-ξ=0
    · simp [hx,PDELibNextR12.PhysicalScaleMoments.density]
    · unfold PDELibNextR12.PhysicalScaleMoments.density
      rw [PDELibNextR12.PhysicalScale.mode_log hδ hx]
  rw [E,integral_sub_right_eq_self (μ:=volume),PDELibNextR12.PhysicalScaleMoments.area_pairing hδ]
  congr 1
  unfold PDELibNextR12.PhysicalScaleMoments.pairing PDELibNextR12.ScaleSource.gram
  congr 1
  exact mul_comm _ _

private theorem mixed_pairing {δ : ℝ} (hδ : 0<δ) (ξ a : ℂ) :
    (∫x : ℂ,cutoffWeight δ (x-ξ)*PDELibNextR12.PhysicalScale.mode δ (x-ξ)*dipole δ w a (x-ξ))=0 := by
  change (∫x : ℂ,PDELibNextR12.PhysicalScaleMoments.mixedDensity δ w a (x-ξ))=0
  rw [integral_sub_right_eq_self (μ:=volume)]
  exact PDELibNextR12.PhysicalScaleMoments.mixed_area_zero hδ w a

private theorem reverse_mixed_pairing {δ : ℝ} (hδ : 0<δ) (ξ a : ℂ) :
    (∫x : ℂ,cutoffWeight δ (x-ξ)*dipole δ w a (x-ξ)*PDELibNextR12.PhysicalScale.mode δ (x-ξ))=0 := by
  simpa only [mul_assoc,mul_comm,mul_left_comm] using mixed_pairing hδ ξ a

private theorem translation_pairing {δ : ℝ} (hδ : 0<δ) (ξ a b : ℂ) :
    (∫x : ℂ,cutoffWeight δ (x-ξ)*dipole δ w a (x-ξ)*dipole δ w b (x-ξ))=
      Real.pi*dot a b*PDELibNextR7.TranslationCutoff.gram := by
  change (∫x : ℂ,PDELibNextR11.PhysicalTranslations.density δ w a b (x-ξ))=_
  rw [PDELibNextR11.PhysicalTranslations.area_pairing_center hδ ξ]
  congr 1
  unfold PDELibNextR9.OrthogonalKernel.pairing PDELibNextR7.TranslationCutoff.gram
  congr 1
  exact mul_comm _ _

/-- Exact physical Gram matrix. No Gram identity or invertibility is assumed. -/
theorem integral_pairing (i j : Fin 3) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    (∫x : ℂ,weight i δ ξ x*mode j δ ξ x)=if i=j then gram i else 0 := by
  fin_cases i <;> fin_cases j
  · simpa [weight,mode,gram] using scale_pairing hδ ξ
  · simpa [weight,mode] using mixed_pairing hδ ξ 1
  · simpa [weight,mode] using mixed_pairing hδ ξ Complex.I
  · simpa [weight,mode] using reverse_mixed_pairing hδ ξ 1
  · simpa [weight,mode,gram,dot] using translation_pairing hδ ξ 1 1
  · simpa [weight,mode,dot] using translation_pairing hδ ξ 1 Complex.I
  · simpa [weight,mode] using reverse_mixed_pairing hδ ξ Complex.I
  · simpa [weight,mode,dot] using translation_pairing hδ ξ Complex.I 1
  · simpa [weight,mode,gram,dot] using translation_pairing hδ ξ Complex.I Complex.I

end PDELibNextR17.JacobiGram
