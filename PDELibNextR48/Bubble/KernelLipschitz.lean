import PDELibNextR48.Bubble.KernelClamp
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A common local Lipschitz bound for the original moving annular kernel

Original private PDELib R48 proofs by OpenAI Codex (contributor kernel_lip_r48).
An exact globally positive clamped representation is locally Lipschitz jointly
in scale, centre and space. Compactness of the physical closure supplies a
single two-point parameter bound, without imposing smoothness on the tent.
The bound is at positive scale; no uniformity as scale tends to zero is claimed.
Inherited authors and notices retained. Private research use only.
-/
noncomputable section
open Real Set Metric Filter Topology
namespace PDELibNextR48.KernelLipschitz
open KernelClamp
open PDELibNextR7.MovingProjection
open PDELibNextR28.BubbleMomentModes (jacobi weight)
open PDELibNextR11.PhysicalTranslations (dot)

private theorem comp_smooth {A E F : Type*} [MetricSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : A → E} {g : E → F} (hf : LocallyLipschitz f)
    (hg : ∀ x, ContDiffAt ℝ 1 g (f x)) : LocallyLipschitz (g ∘ f) := by
  intro x
  obtain ⟨K,U,hU,hfU⟩ := hf x
  obtain ⟨L,V,hV,hgV⟩ := (hg x).exists_lipschitzOnWith
  refine ⟨L*K,U∩f ⁻¹' V,inter_mem hU (hf.continuous.continuousAt hV),?_⟩
  exact hgV.comp (hfU.mono inter_subset_left)
    ((mapsTo_preimage f V).mono_left inter_subset_right)

private theorem real_mul {A : Type*} [MetricSpace A] {f g : A → ℝ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x*g x) := by
  exact comp_smooth (g := fun z : ℝ × ℝ => z.1*z.2) (hf.prodMk hg) (fun _ => by fun_prop)

private theorem real_inv {A : Type*} [MetricSpace A] {f : A → ℝ}
    (hf : LocallyLipschitz f) (hn : ∀ x, f x≠0) :
    LocallyLipschitz (fun x => (f x)⁻¹) :=
  comp_smooth hf (fun x => contDiffAt_id.inv (hn x))

private theorem real_div {A : Type*} [MetricSpace A] {f g : A → ℝ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) (hn : ∀ x, g x≠0) :
    LocallyLipschitz (fun x => f x/g x) := by
  simpa only [div_eq_mul_inv] using real_mul hf (real_inv hg hn)

private theorem real_log {A : Type*} [MetricSpace A] {f : A → ℝ}
    (hf : LocallyLipschitz f) (hn : ∀ x, f x≠0) :
    LocallyLipschitz (fun x => Real.log (f x)) :=
  comp_smooth hf (fun x => contDiffAt_id.log (hn x))

private theorem real_pow {A : Type*} [MetricSpace A] {f : A → ℝ}
    (hf : LocallyLipschitz f) (n : ℕ) :
    LocallyLipschitz (fun x => f x^n) :=
  comp_smooth hf (fun _ => contDiffAt_id.pow n)

/-- The unchanged tent is globally Lipschitz and hence locally Lipschitz. -/
theorem cutoff_locallyLipschitz :
    LocallyLipschitz PDELibNextR7.TranslationCutoff.cutoff := by
  exact ((LocallyLipschitz.const (1:ℝ)).sub
    (lipschitzWith_one_norm.locallyLipschitz : LocallyLipschitz (fun x : ℝ => ‖x‖))).const_max 0

/-- Joint local Lipschitz regularity of the exact clamped representation. -/
theorem clampedWeight_locallyLipschitz {a c : ℝ} (ha : 0<a) (hc : 0<c) (i : Fin 3) :
    LocallyLipschitz (fun z : (ℝ × ℂ) × ℂ => clampedWeight a c i z.1 z.2) := by
  have hs : LocallyLipschitz (fun z : (ℝ × ℂ) × ℂ => max a z.1.1) :=
    ((LipschitzWith.prod_fst.comp LipschitzWith.prod_fst).locallyLipschitz).const_max a
  have hv : LocallyLipschitz (fun z : (ℝ × ℂ) × ℂ => z.2-z.1.2) :=
    LipschitzWith.prod_snd.locallyLipschitz.sub
      ((LipschitzWith.prod_snd.comp LipschitzWith.prod_fst).locallyLipschitz)
  have hr : LocallyLipschitz (fun z : (ℝ × ℂ) × ℂ => ‖z.2-z.1.2‖) :=
    lipschitzWith_one_norm.locallyLipschitz.comp hv
  have hrc : LocallyLipschitz (fun z : (ℝ × ℂ) × ℂ => max c ‖z.2-z.1.2‖) := hr.const_max c
  have hspos (z : (ℝ × ℂ) × ℂ) : 0<max a z.1.1 := ha.trans_le (le_max_left _ _)
  have hrcpos (z : (ℝ × ℂ) × ℂ) : 0<max c ‖z.2-z.1.2‖ := hc.trans_le (le_max_left _ _)
  have hratio := real_div hrc hs (fun z => (hspos z).ne')
  have hlog := real_log hratio (fun z => div_ne_zero (hrcpos z).ne' (hspos z).ne')
  have hcut := cutoff_locallyLipschitz.comp hlog
  have hfactor := real_div hcut (real_pow hrc 2) (fun z => pow_ne_zero 2 (hrcpos z).ne')
  have hden := (real_pow hs 2).add (real_pow hr 2)
  have hdenne (z : (ℝ × ℂ) × ℂ) : (max a z.1.1)^2+‖z.2-z.1.2‖^2≠0 := by
    have := hspos z
    positivity
  have H (b : ℂ) : LocallyLipschitz (fun z : (ℝ × ℂ) × ℂ =>
      2*(max a z.1.1)*dot b (z.2-z.1.2)/((max a z.1.1)^2+‖z.2-z.1.2‖^2)) := by
    apply real_div _ hden hdenne
    apply real_mul (real_mul (LocallyLipschitz.const 2) hs)
    exact comp_smooth (g := dot b) hv (fun _ => by
      exact (contDiffAt_const.mul Complex.reCLM.contDiff.contDiffAt).add
        (contDiffAt_const.mul Complex.imCLM.contDiff.contDiffAt))
  have hj : LocallyLipschitz (fun z : (ℝ × ℂ) × ℂ => jacobi (max a z.1.1) z.1.2 i z.2) := by
    fin_cases i
    · exact real_div ((real_pow hr 2).sub (real_pow hs 2)) hden hdenne
    · change LocallyLipschitz (fun z : (ℝ × ℂ) × ℂ =>
        PDELibNextR11.PhysicalTranslations.dipole (max a z.1.1)
          PDELibNextR7.TranslationGreen.w 1 (z.2-z.1.2))
      simp_rw [PDELibNextR11.PhysicalJacobi.dipole_rational (hspos _)]
      exact H 1
    · change LocallyLipschitz (fun z : (ℝ × ℂ) × ℂ =>
        PDELibNextR11.PhysicalTranslations.dipole (max a z.1.1)
          PDELibNextR7.TranslationGreen.w Complex.I (z.2-z.1.2))
      simp_rw [PDELibNextR11.PhysicalJacobi.dipole_rational (hspos _)]
      exact H Complex.I
  exact real_mul hfactor hj

/-- A genuine common local parameter bound for each of the three original
annular Jacobi kernels, uniform on the full compact physical closure.
The same neighbourhood has positive scale throughout. -/
theorem exists_uniform_local_lipschitz (D : Domain) (p : ℝ × ℂ)
    (hp : 0 < p.1) (i : Fin 3) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      (∀ q ∈ ball p η, 0 < q.1) ∧
      ∀ x ∈ closure D.region, ∀ q ∈ ball p η, ∀ r ∈ ball p η,
        ‖weight q.1 q.2 i x - weight r.1 r.2 i x‖ ≤ C * ‖q-r‖ := by
  let a := p.1/2
  let c := a*Real.exp (-1)
  let η := p.1/4
  have ha : 0<a := by dsimp [a]; positivity
  have hc : 0<c := mul_pos ha (Real.exp_pos _)
  have hη : 0<η := by dsimp [η]; positivity
  have hscale (q : ℝ × ℂ) (hq : q ∈ closedBall p η) : a ≤ q.1 := by
    have hn : ‖q-p‖ ≤ η := by simpa only [mem_closedBall, dist_eq_norm] using hq
    have hf := (norm_fst_le (q-p)).trans hn
    change ‖q.1-p.1‖ ≤ η at hf
    rw [Real.norm_eq_abs, abs_le] at hf
    dsimp [a, η] at *
    linarith [hf.1]
  have hcompact : IsCompact (closedBall p η ×ˢ closure D.region) :=
    (isCompact_closedBall p η).prod D.compact
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcompact
    (clampedWeight_locallyLipschitz ha hc i).locallyLipschitzOn
  refine ⟨(K:ℝ)+1,η,by positivity,hη,?_,?_⟩
  · intro q hq
    exact ha.trans_le (hscale q (ball_subset_closedBall hq))
  · intro x hx q hq r hr
    have hqc := ball_subset_closedBall hq
    have hrc := ball_subset_closedBall hr
    have H := hK.dist_le_mul (q,x) ⟨hqc,hx⟩ (r,x) ⟨hrc,hx⟩
    rw [clampedWeight_eq_weight ha hc le_rfl i (hscale q hqc) x,
      clampedWeight_eq_weight ha hc le_rfl i (hscale r hrc) x,
      dist_prod_same_right, dist_eq_norm, dist_eq_norm] at H
    exact H.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end PDELibNextR48.KernelLipschitz
