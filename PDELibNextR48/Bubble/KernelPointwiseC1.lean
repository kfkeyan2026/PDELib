import PDELibNextR47.Bubble.MomentKernelAE

/-!
# Spatial almost-everywhere C¹ of the original moment kernel in its parameters

Original private PDELib R48 proofs by OpenAI Codex (contributor kernel_c1ae_r48),
strengthening the accepted R47 pointwise differentiability argument. The actual
triangular cutoff, Jacobi modes and physical kernel are unchanged. At a fixed
positive base scale, the three slope circles are null; the centre has a genuine
zero parameter neighbourhood. These are pointwise-in-space C¹ results, not yet
an L¹-valued or moment-operator C¹ theorem. Inherited PDELib and Mathlib authors
and notices are retained. Personal research only; no external publication.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR48.KernelPointwiseC1
open PDELibNextR28.BubbleMomentModes (jacobi weight)
open PDELibNextR10.PhysicalOrthogonality (cutoffWeight logRadius)
open PDELibNextR7.TranslationCutoff (cutoff)
open PDELibNextR11.PhysicalTranslations (dipole dot)
open PDELibNextR7.TranslationGreen (w)

/-- The actual triangular cutoff is C¹ away from its three corners. -/
theorem cutoff_contDiffAt {t : ℝ} (hm : t≠-1) (h0 : t≠0) (hp : t≠1) :
    ContDiffAt ℝ 1 cutoff t := by
  have ha : |t|≠1 := by
    intro h
    rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp h with h|h
    · exact hp h
    · exact hm h
  rcases lt_or_gt_of_ne ha with hi|ho
  · have hd : ContDiffAt ℝ 1 (fun s : ℝ => 1-|s|) t :=
      (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => (1:ℝ)) t).sub (contDiffAt_abs h0)
    apply hd.congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hi] with s hs
    exact max_eq_right (by linarith)
  · apply (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => (0:ℝ)) t).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt ho] with s hs
    exact max_eq_left (by linarith)

/-- The actual three rational Jacobi modes are smooth in scale and centre at positive scale. -/
theorem jacobi_contDiffAt {δ : ℝ} (hδ : 0<δ) (ξ x : ℂ) (i : Fin 3) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℂ => jacobi p.1 p.2 i x) (δ,ξ) := by
  have hd : ContDiffAt ℝ 1 (fun p : ℝ × ℂ => x-p.2) (δ,ξ) :=
    contDiffAt_const.sub contDiffAt_snd
  have hr := hd.norm_sq ℝ
  have hden := (contDiffAt_fst.pow 2).add hr
  have hn : δ^2+‖x-ξ‖^2≠0 := by positivity
  have hp : ∀ᶠ p : ℝ × ℂ in 𝓝 (δ,ξ),0<p.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt hδ
  have H (a : ℂ) : ContDiffAt ℝ 1
      (fun p : ℝ × ℂ => dipole p.1 w a (x-p.2)) (δ,ξ) := by
    have hdip : ContDiffAt ℝ 1
        (fun p : ℝ × ℂ => 2*p.1*dot a (x-p.2)/(p.1^2+‖x-p.2‖^2)) (δ,ξ) := by
      simp only [div_eq_mul_inv]
      apply ContDiffAt.mul _ (hden.inv hn)
      unfold dot
      exact (contDiffAt_const.mul contDiffAt_fst).mul
        ((contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp (δ,ξ) hd)).add
          (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp (δ,ξ) hd)))
    apply hdip.congr_of_eventuallyEq
    filter_upwards [hp] with p hp'
    exact PDELibNextR11.PhysicalJacobi.dipole_rational hp' a _
  fin_cases i
  · change ContDiffAt ℝ 1
      (fun p : ℝ × ℂ => (‖x-p.2‖^2-p.1^2)/(p.1^2+‖x-p.2‖^2)) (δ,ξ)
    simp only [div_eq_mul_inv]
    exact (hr.sub (contDiffAt_fst.pow 2)).mul (hden.inv hn)
  · exact H 1
  · exact H Complex.I

/-- The original weight is C¹ away from its centre and slope circles. -/
theorem weight_contDiffAt_of_log_ne {δ : ℝ} (hδ : 0<δ) (ξ x : ℂ) (i : Fin 3)
    (hx : x≠ξ) (hm : logRadius δ ‖x-ξ‖≠-1)
    (h0 : logRadius δ ‖x-ξ‖≠0) (hp : logRadius δ ‖x-ξ‖≠1) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℂ => weight p.1 p.2 i x) (δ,ξ) := by
  have hsub : ContDiffAt ℝ 1 (fun p : ℝ × ℂ => x-p.2) (δ,ξ) :=
    contDiffAt_const.sub contDiffAt_snd
  have hn : x-ξ≠0 := sub_ne_zero.mpr hx
  have hr := hsub.norm ℝ hn
  have hl : ContDiffAt ℝ 1 (fun p : ℝ × ℂ => logRadius p.1 ‖x-p.2‖) (δ,ξ) :=
    by
      unfold logRadius
      simp only [div_eq_mul_inv]
      exact (hr.mul (contDiffAt_fst.inv hδ.ne')).log
        (mul_ne_zero (norm_ne_zero_iff.mpr hn) (inv_ne_zero hδ.ne'))
  have hc := (cutoff_contDiffAt hm h0 hp).comp (δ,ξ) hl
  change ContDiffAt ℝ 1 (fun p : ℝ × ℂ =>
    (cutoff (logRadius p.1 ‖x-p.2‖)/‖x-p.2‖^2)*jacobi p.1 p.2 i x) (δ,ξ)
  simp only [div_eq_mul_inv]
  exact (hc.mul ((hr.pow 2).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)))).mul
    (jacobi_contDiffAt hδ ξ x i)

/-- Vanishing on an actual inner annulus neighbourhood handles the centre itself. -/
theorem weight_contDiffAt_center {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℂ => weight p.1 p.2 i ξ) (δ,ξ) := by
  apply (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ × ℂ => (0:ℝ)) (δ,ξ)).congr_of_eventuallyEq
  have hd : Continuous (fun p : ℝ × ℂ => p.1) := continuous_fst
  have hr : Continuous (fun p : ℝ × ℂ => ‖ξ-p.2‖) := by fun_prop
  have hlt : ‖ξ-(δ,ξ).2‖ < (δ,ξ).1*Real.exp (-1) := by
    simp only [sub_self,norm_zero]
    exact mul_pos hδ (Real.exp_pos _)
  filter_upwards [continuousAt_const.eventually_lt hd.continuousAt hδ,
    hr.continuousAt.eventually_lt (hd.mul_const (Real.exp (-1))).continuousAt hlt] with p hp hlt'
  simp only [weight,PDELibNextR10.PhysicalSupport.cutoffWeight_inner hp hlt'.le,zero_mul]

open PDELibNextR47.MomentKernelAE (ae_norm_ne)

private theorem logRadius_ne_of_radius_ne {δ : ℝ} (hδ : 0<δ) {ξ x : ℂ}
    (hx : x≠ξ) {t : ℝ} (ht : ‖x-ξ‖≠δ*Real.exp t) :
    logRadius δ ‖x-ξ‖≠t := by
  intro he
  have hr : 0<‖x-ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hh := congrArg Real.exp he
  rw [logRadius,Real.exp_log (div_pos hr hδ)] at hh
  apply ht
  exact (div_eq_iff hδ.ne').mp hh |>.trans (mul_comm _ _)

/-- Genuine spatial-a.e. parameter C¹ of the unmodified original kernel.
Only the three circles are discarded; the moving centre is handled by local zero. -/
theorem weight_ae_contDiffAt {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    ∀ᵐ x : ℂ, ContDiffAt ℝ 1 (fun p : ℝ × ℂ => weight p.1 p.2 i x) (δ,ξ) := by
  filter_upwards [ae_norm_ne ξ (δ*Real.exp (-1)),ae_norm_ne ξ (δ*Real.exp 0),
    ae_norm_ne ξ (δ*Real.exp 1)] with x hm h0 hp
  by_cases hx : x=ξ
  · subst x
    exact weight_contDiffAt_center hδ ξ i
  · exact weight_contDiffAt_of_log_ne hδ ξ x i hx
      (logRadius_ne_of_radius_ne hδ hx hm)
      (logRadius_ne_of_radius_ne hδ hx h0)
      (logRadius_ne_of_radius_ne hδ hx hp)

/-- The actual parameter derivative is continuous at almost every spatial point.
No L¹ domination or operator-norm conclusion is inferred here. -/
theorem weight_ae_continuousAt_fderiv {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i : Fin 3) :
    ∀ᵐ x : ℂ, ContinuousAt
      (fun p : ℝ × ℂ => fderiv ℝ (fun q : ℝ × ℂ => weight q.1 q.2 i x) p) (δ,ξ) := by
  filter_upwards [weight_ae_contDiffAt hδ ξ i] with x hx
  exact hx.continuousAt_fderiv (by norm_num)

end PDELibNextR48.KernelPointwiseC1
