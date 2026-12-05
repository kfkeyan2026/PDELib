import PDELibNextR28.Bubble.BubbleMomentParameters
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Almost-everywhere parameter differentiability of the original annular moment kernel

Original private PDELib R47 proofs by OpenAI Codex (contributor parameter_r47).
The original triangular cutoff and original Jacobi modes are retained. The three
moving slope circles have planar measure zero. This is a pointwise-a.e. result
at each fixed positive scale, not differentiability in a supremum norm or the
operator-norm C¹ statement for integrated moment functionals.
Retain inherited PDELib and Mathlib authors/notices. Private research use only.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR47.MomentKernelAE
open PDELibNextR28.BubbleMomentModes (jacobi weight)
open PDELibNextR10.PhysicalOrthogonality (cutoffWeight logRadius)
open PDELibNextR7.TranslationCutoff (cutoff)
open PDELibNextR11.PhysicalTranslations (dipole dot)
open PDELibNextR7.TranslationGreen (w)

/-- The actual triangular cutoff is differentiable away from its three corners. -/
theorem cutoff_differentiableAt {t : ℝ} (hm : t≠-1) (h0 : t≠0) (hp : t≠1) :
    DifferentiableAt ℝ cutoff t := by
  have ha : |t|≠1 := by
    intro h
    rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp h with h|h
    · exact hp h
    · exact hm h
  rcases lt_or_gt_of_ne ha with hi|ho
  · have hd : DifferentiableAt ℝ (fun s : ℝ => 1-|s|) t :=
      (differentiableAt_const 1).sub (differentiableAt_abs h0)
    apply hd.congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hi] with s hs
    exact max_eq_right (by linarith)
  · apply (differentiableAt_const 0 : DifferentiableAt ℝ (fun _ : ℝ => (0:ℝ)) t).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt ho] with s hs
    exact max_eq_left (by linarith)

/-- The actual three rational Jacobi modes are smooth in scale and centre at positive scale. -/
theorem jacobi_differentiableAt {δ : ℝ} (hδ : 0<δ) (ξ x : ℂ) (i : Fin 3) :
    DifferentiableAt ℝ (fun p : ℝ × ℂ => jacobi p.1 p.2 i x) (δ,ξ) := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℂ => x-p.2) (δ,ξ) :=
    (differentiableAt_const x).sub differentiableAt_snd
  have hr := hd.norm_sq ℝ
  have hden := (differentiableAt_fst.pow 2).add hr
  have hn : δ^2+‖x-ξ‖^2≠0 := by positivity
  have hp : ∀ᶠ p : ℝ × ℂ in 𝓝 (δ,ξ),0<p.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt hδ
  have H (a : ℂ) : DifferentiableAt ℝ
      (fun p : ℝ × ℂ => dipole p.1 w a (x-p.2)) (δ,ξ) := by
    have hdip : DifferentiableAt ℝ
        (fun p : ℝ × ℂ => 2*p.1*dot a (x-p.2)/(p.1^2+‖x-p.2‖^2)) (δ,ξ) := by
      simp only [div_eq_mul_inv]
      apply DifferentiableAt.mul _ (hden.inv hn)
      unfold dot
      fun_prop
    apply hdip.congr_of_eventuallyEq
    filter_upwards [hp] with p hp'
    exact PDELibNextR11.PhysicalJacobi.dipole_rational hp' a _
  fin_cases i
  · change DifferentiableAt ℝ
      (fun p : ℝ × ℂ => (‖x-p.2‖^2-p.1^2)/(p.1^2+‖x-p.2‖^2)) (δ,ξ)
    simp only [div_eq_mul_inv]
    exact (hr.sub (differentiableAt_fst.pow 2)).mul (hden.inv hn)
  · exact H 1
  · exact H Complex.I

/-- The original weight is differentiable away from its centre and slope circles. -/
theorem weight_differentiableAt_of_log_ne {δ : ℝ} (hδ : 0<δ) (ξ x : ℂ) (i : Fin 3)
    (hx : x≠ξ) (hm : logRadius δ ‖x-ξ‖≠-1)
    (h0 : logRadius δ ‖x-ξ‖≠0) (hp : logRadius δ ‖x-ξ‖≠1) :
    DifferentiableAt ℝ (fun p : ℝ × ℂ => weight p.1 p.2 i x) (δ,ξ) := by
  have hsub : DifferentiableAt ℝ (fun p : ℝ × ℂ => x-p.2) (δ,ξ) :=
    (differentiableAt_const x).sub differentiableAt_snd
  have hn : x-ξ≠0 := sub_ne_zero.mpr hx
  have hr := hsub.norm ℝ hn
  have hl : DifferentiableAt ℝ (fun p : ℝ × ℂ => logRadius p.1 ‖x-p.2‖) (δ,ξ) :=
    by
      unfold logRadius
      simp only [div_eq_mul_inv]
      exact (hr.mul (differentiableAt_fst.inv hδ.ne')).log
        (mul_ne_zero (norm_ne_zero_iff.mpr hn) (inv_ne_zero hδ.ne'))
  have hc := (cutoff_differentiableAt hm h0 hp).comp (δ,ξ) hl
  change DifferentiableAt ℝ (fun p : ℝ × ℂ =>
    (cutoff (logRadius p.1 ‖x-p.2‖)/‖x-p.2‖^2)*jacobi p.1 p.2 i x) (δ,ξ)
  simp only [div_eq_mul_inv]
  exact (hc.mul ((hr.pow 2).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)))).mul
    (jacobi_differentiableAt hδ ξ x i)

/-- Vanishing on an actual inner annulus neighbourhood handles the centre itself. -/
theorem weight_differentiableAt_center {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    DifferentiableAt ℝ (fun p : ℝ × ℂ => weight p.1 p.2 i ξ) (δ,ξ) := by
  apply (differentiableAt_const 0 : DifferentiableAt ℝ (fun _ : ℝ × ℂ => (0:ℝ)) (δ,ξ)).congr_of_eventuallyEq
  have hd : Continuous (fun p : ℝ × ℂ => p.1) := continuous_fst
  have hr : Continuous (fun p : ℝ × ℂ => ‖ξ-p.2‖) := by fun_prop
  have hlt : ‖ξ-(δ,ξ).2‖ < (δ,ξ).1*Real.exp (-1) := by
    simp only [sub_self,norm_zero]
    exact mul_pos hδ (Real.exp_pos _)
  filter_upwards [continuousAt_const.eventually_lt hd.continuousAt hδ,
    hr.continuousAt.eventually_lt (hd.mul_const (Real.exp (-1))).continuousAt hlt] with p hp hlt'
  simp only [weight,PDELibNextR10.PhysicalSupport.cutoffWeight_inner hp hlt'.le,zero_mul]

/-- Each exceptional radius is an actual planar null circle. -/
theorem ae_norm_ne (ξ : ℂ) (r : ℝ) : ∀ᵐ x : ℂ, ‖x-ξ‖≠r := by
  apply ae_iff.mpr
  simpa only [not_not,←dist_eq_norm,←mem_sphere,Set.ofPred_mem_eq] using
    Measure.addHaar_sphere (volume : Measure ℂ) ξ r

private theorem logRadius_ne_of_radius_ne {δ : ℝ} (hδ : 0<δ) {ξ x : ℂ}
    (hx : x≠ξ) {t : ℝ} (ht : ‖x-ξ‖≠δ*Real.exp t) :
    logRadius δ ‖x-ξ‖≠t := by
  intro he
  have hr : 0<‖x-ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hh := congrArg Real.exp he
  rw [logRadius,Real.exp_log (div_pos hr hδ)] at hh
  apply ht
  exact (div_eq_iff hδ.ne').mp hh |>.trans (mul_comm _ _)

/-- Genuine a.e. parameter differentiability of the unmodified original kernel.
Only the three circles are discarded; the moving centre is handled by local zero. -/
theorem weight_ae_differentiableAt {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    ∀ᵐ x : ℂ, DifferentiableAt ℝ (fun p : ℝ × ℂ => weight p.1 p.2 i x) (δ,ξ) := by
  filter_upwards [ae_norm_ne ξ (δ*Real.exp (-1)),ae_norm_ne ξ (δ*Real.exp 0),
    ae_norm_ne ξ (δ*Real.exp 1)] with x hm h0 hp
  by_cases hx : x=ξ
  · subst x
    exact weight_differentiableAt_center hδ ξ i
  · exact weight_differentiableAt_of_log_ne hδ ξ x i hx
      (logRadius_ne_of_radius_ne hδ hx hm)
      (logRadius_ne_of_radius_ne hδ hx h0)
      (logRadius_ne_of_radius_ne hδ hx hp)

end PDELibNextR47.MomentKernelAE
