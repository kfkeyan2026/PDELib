import PDELibNextR28.Bubble.BubbleMomentDomain
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Genuine smooth compact bubble modes with the original physical moments

Original private PDELib R29 proofs by OpenAI Codex (contributor smooth_basis_r29).
Mathlib's canonical smooth bump (Mathlib contributors) is used with actual
radii δ exp(1) and 2δ exp(1). The rational scale/translation modes are the
already accepted R28 physical functions, including their centre values.
Their global smoothness is proved, not an input. The bump equals one on the
entire actual moment support, so the previously computed physical Gram
matrix is reused exactly. This is a moment section, not a Jacobi kernel or
an asserted inverse. Preserve all inherited source/author/license notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric MeasureTheory
namespace PDELibNextR29.SmoothBubbleBasis
open PDELibNextR28.BubbleMomentModes (jacobi weight gram)

/-- All actual physical modes are smooth even at the moving centre. -/
theorem jacobi_smooth {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) (n : ℕ∞) :
    ContDiff ℝ n (jacobi δ ξ i) := by
  have hs : ContDiff ℝ n (fun x : ℂ => ‖x-ξ‖^2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℂ
  have hn (x : ℂ) : δ^2+‖x-ξ‖^2≠0 := by positivity
  have hr : ContDiff ℝ n (fun x : ℂ => (x-ξ).re) :=
    Complex.reCLM.contDiff.comp (contDiff_id.sub contDiff_const)
  have hi : ContDiff ℝ n (fun x : ℂ => (x-ξ).im) :=
    Complex.imCLM.contDiff.comp (contDiff_id.sub contDiff_const)
  fin_cases i
  · change ContDiff ℝ n (fun x : ℂ => (‖x-ξ‖^2-δ^2)/(δ^2+‖x-ξ‖^2))
    exact (hs.sub contDiff_const).div (contDiff_const.add hs) hn
  · change ContDiff ℝ n (fun x : ℂ =>
      PDELibNextR11.PhysicalTranslations.dipole δ PDELibNextR7.TranslationGreen.w 1 (x-ξ))
    simp_rw [PDELibNextR11.PhysicalJacobi.dipole_rational hδ]
    apply ContDiff.div _ (contDiff_const.add hs) hn
    unfold PDELibNextR11.PhysicalTranslations.dot
    exact contDiff_const.mul ((contDiff_const.mul hr).add (contDiff_const.mul hi))
  · change ContDiff ℝ n (fun x : ℂ =>
      PDELibNextR11.PhysicalTranslations.dipole δ PDELibNextR7.TranslationGreen.w Complex.I (x-ξ))
    simp_rw [PDELibNextR11.PhysicalJacobi.dipole_rational hδ]
    apply ContDiff.div _ (contDiff_const.add hs) hn
    unfold PDELibNextR11.PhysicalTranslations.dot
    exact contDiff_const.mul ((contDiff_const.mul hr).add (contDiff_const.mul hi))

/-- Explicit nonsingular formulas, retaining the accepted physical normalization. -/
theorem jacobi_rational {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) (x : ℂ) :
    jacobi δ ξ i x =
      ![(‖x-ξ‖^2-δ^2)/(δ^2+‖x-ξ‖^2),
        2*δ*(x-ξ).re/(δ^2+‖x-ξ‖^2),
        2*δ*(x-ξ).im/(δ^2+‖x-ξ‖^2)] i := by
  fin_cases i
  · rfl
  · change PDELibNextR11.PhysicalTranslations.dipole δ
      PDELibNextR7.TranslationGreen.w 1 (x-ξ)=_
    rw [PDELibNextR11.PhysicalJacobi.dipole_rational hδ]
    simp [PDELibNextR11.PhysicalTranslations.dot]
  · change PDELibNextR11.PhysicalTranslations.dipole δ
      PDELibNextR7.TranslationGreen.w Complex.I (x-ξ)=_
    rw [PDELibNextR11.PhysicalJacobi.dipole_rational hδ]
    simp [PDELibNextR11.PhysicalTranslations.dot]

/-- Smooth cutoff with the same support radius as the R28 C0 basis. -/
def cutoff {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) : ContDiffBump ξ :=
  ⟨δ*Real.exp 1,2*(δ*Real.exp 1),by positivity,by have := Real.exp_pos (1:ℝ); nlinarith⟩

def basis {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) (x : ℂ) : ℝ :=
  cutoff hδ ξ x * jacobi δ ξ i x

theorem basis_smooth {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) (n : ℕ∞) :
    ContDiff ℝ n (basis hδ ξ i) :=
  (cutoff hδ ξ).contDiff.mul (jacobi_smooth hδ ξ i n)

theorem basis_continuous {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    Continuous (basis hδ ξ i) := (basis_smooth hδ ξ i 0).continuous

theorem basis_compact {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    HasCompactSupport (basis hδ ξ i) := (cutoff hδ ξ).hasCompactSupport.mul_right

theorem basis_tsupport {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    tsupport (basis hδ ξ i) ⊆ closedBall ξ (2*(δ*Real.exp 1)) := by
  exact tsupport_mul_subset_left.trans (by rw [(cutoff hδ ξ).tsupport_eq]; rfl)

theorem basis_zero {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) {x : ℂ}
    (hx : 2*(δ*Real.exp 1)≤‖x-ξ‖) : basis hδ ξ i x=0 := by
  have hz : cutoff hδ ξ x=0 := (cutoff hδ ξ).zero_of_le_dist (by
    simpa only [cutoff,dist_eq_norm] using hx)
  simp only [basis,hz,zero_mul]

theorem basis_abs_le {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) (x : ℂ) :
    |basis hδ ξ i x|≤1 := by
  rw [basis,abs_mul,abs_of_nonneg (cutoff hδ ξ).nonneg]
  exact (mul_le_mul_of_nonneg_left
    (PDELibNextR28.BubbleMomentDomain.jacobi_abs_le hδ ξ i x)
    (cutoff hδ ξ).nonneg).trans (by simpa using (cutoff hδ ξ).le_one)

/-- The old physical moment weight sees the uncut true mode exactly. -/
theorem weight_basis {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i j : Fin 3) (x : ℂ) :
    weight δ ξ i x*basis hδ ξ j x=weight δ ξ i x*jacobi δ ξ j x := by
  by_cases hx : ‖x-ξ‖≤δ*Real.exp 1
  · have h : cutoff hδ ξ x=1 := (cutoff hδ ξ).one_of_mem_closedBall (by
      simpa only [cutoff,mem_closedBall,dist_eq_norm] using hx)
    simp only [basis,h,one_mul]
  · simp only [PDELibNextR28.BubbleMomentModes.weight_outer hδ ξ i (le_of_not_ge hx),zero_mul]

theorem product_integrable {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i j : Fin 3) :
    Integrable (fun x => weight δ ξ i x*basis hδ ξ j x) := by
  simp_rw [weight_basis hδ]
  exact PDELibNextR28.BubbleMomentModes.product_integrable hδ ξ i j

/-- No new abstract Gram hypothesis: this is the accepted physical area matrix. -/
theorem basis_gram {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i j : Fin 3) :
    (∫ x, weight δ ξ i x*basis hδ ξ j x)=if i=j then gram i else 0 := by
  simp_rw [weight_basis hδ]
  exact PDELibNextR28.BubbleMomentModes.actual_gram hδ ξ i j

end PDELibNextR29.SmoothBubbleBasis
