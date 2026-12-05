import PDELib.Elliptic.DiskPoisson
import PDELib.External.DifferentialGeometry.Analysis.Integration.Integral.Laplacian
import PDELibNextR7.Bubble.MovingProjection
import PDELibNextR22.Bubble.SmoothWeakEquation

/-!
# Actual Poisson solutions on the entire regular planar domain

Original private PDELib R24 proofs by OpenAI Codex /general_domain_r24.
The particular solution is the inherited normalized logarithmic convolution,
credited to qinz1yang/differential-geometry and PDELib's DiskPoisson authors.
The correction is the actual R4 Perron envelope, via the R7 geometric Domain.
No conformal chart or inverse is supplied. Sources are genuinely compact C²
functions on the whole plane; boundary data need only be continuous on the
actual frontier. The equation is on the entire original domain, with no inner
disk zero extension and hence no introduced interface distribution. This does
not assert a uniform projected-Jacobi inverse or general continuous-source
regularity. Preserve inherited authorship and personal research-use notices.
-/
noncomputable section
open Set Metric InnerProductSpace MeasureTheory
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR24.GeneralDomainPoisson
open PDELibNextR7.MovingProjection
open PDELib.Elliptic DomainPerron

/-- Whole-plane logarithmic potential plus the actual Perron boundary correction. -/
def solution (D : Domain) (f g : ℂ → ℝ) : ℂ → ℝ :=
  DiskPoisson.potential f + lift D (g-DiskPoisson.potential f)

/-- Classical regular-domain solvability, with the genuine constructed field. -/
theorem solve (D : Domain) {f g : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f)
    (hg : ContinuousOn g (frontier D.region)) :
    ContinuousOn (solution D f g) (closure D.region) ∧
    (∀z∈D.region, ContDiffAt ℝ 2 (solution D f g) z ∧
      Laplacian.laplacian (solution D f g) z = -f z) ∧
    EqOn (solution D f g) g (frontier D.region) ∧
    ∀v : ℂ → ℝ, ContinuousOn v (closure D.region) →
      (∀z∈D.region, ContDiffAt ℝ 2 v z ∧ Laplacian.laplacian v z = -f z) →
      EqOn v g (frontier D.region) → EqOn v (solution D f g) (closure D.region) := by
  let p := DiskPoisson.potential f
  have hp : ContDiff ℝ 2 p := DiskPoisson.contDiff_potential hc hf
  have hb := lift_spec D (hg.sub hp.continuous.continuousOn)
  refine ⟨hp.continuous.continuousOn.add hb.1.continuousOn,?_,?_,?_⟩
  · intro z hz
    obtain ⟨h₁,h₂⟩ := hb.1.1 z hz
    exact ⟨hp.contDiffAt.add h₁,by
      change Laplacian.laplacian (p+lift D (g-p)) z = -f z
      rw [hp.contDiffAt.laplacian_add h₁,h₂.self_of_nhds,Pi.zero_apply,add_zero]
      exact DiskPoisson.laplacian_potential hc hf z⟩
  · intro z hz
    change p z+lift D (g-p) z=g z
    rw [hb.2 hz]
    change p z+(g z-p z)=g z
    ring
  · intro v hv hvi hvt
    have hH : HarmonicContOnCl (v-p) D.region := by
      refine ⟨fun z hz => ⟨(hvi z hz).1.sub hp.contDiffAt,?_⟩,
        hv.sub hp.continuous.continuousOn⟩
      filter_upwards [D.isOpen.mem_nhds hz] with y hy
      rw [(hvi y hy).1.laplacian_sub hp.contDiffAt,(hvi y hy).2,
        show Laplacian.laplacian p y = -f y from DiskPoisson.laplacian_potential hc hf y]
      simp
    have he := envelope_eq D.isOpen D.compact hH
      (g:=g-p) (fun x hx => by change v x-p x=g x-p x;rw [hvt hx])
    intro z hz
    have H := he hz
    change lift D (g-p) z=v z-p z at H
    change v z=p z+lift D (g-p) z
    linarith

/-- Different compact smooth ambient extensions of the same physical source
give exactly the same solution throughout the closed original domain. -/
theorem source_locality (D : Domain) {f q g : ℂ → ℝ}
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ 2 f)
    (hqc : HasCompactSupport q) (hq : ContDiff ℝ 2 q)
    (hg : ContinuousOn g (frontier D.region)) (he : EqOn f q D.region) :
    EqOn (solution D f g) (solution D q g) (closure D.region) := by
  have F := solve D hfc hf hg
  have Q := solve D hqc hq hg
  apply Q.2.2.2 _ F.1 _ F.2.2.1
  intro z hz
  exact ⟨(F.2.1 z hz).1,(F.2.1 z hz).2.trans (congrArg Neg.neg (he hz))⟩

/-- Classical local integration by parts on the entire original domain.
No continuation of the solution across its boundary is required. -/
theorem weak_pairing (D : Domain) {f g : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f)
    (hg : ContinuousOn g (frontier D.region))
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D.region) :
    (∫x : ℂ,solution D f g x*Laplacian.laplacian φ x) =
      ∫x : ℂ,(-f x)*φ x := by
  have H := solve D hc hf hg
  have hp := integral_smul_laplacian_eq_integral_laplacian_smul (μ:=volume)
    hφ hφc (fun x hx => (H.2.1 x (hs hx)).1)
  calc
    _ = ∫x : ℂ,φ x*Laplacian.laplacian (solution D f g) x := by
      simpa only [smul_eq_mul,mul_comm] using hp.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : φ x=0
      · simp [hx]
      · rw [(H.2.1 x (hs (subset_tsupport φ hx))).2,mul_comm]

/-- Conventional compact smooth testing of the actual full-domain Poisson solution. -/
theorem smooth_weak (D : Domain) {f g : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f)
    (hg : ContinuousOn g (frontier D.region)) :
    PDELibNextR22.SmoothWeakEquation.SmoothWeakOn D.region
      (solution D f g) (fun _ => 0) (fun x => -f x) := by
  intro φ hφ hφc hs
  simpa only [PDELibNextR15.WeakRemovableBasic.adjoint,zero_mul,add_zero] using
    weak_pairing D hc hf hg (hφ.of_le (by simp)) hφc hs

/-- A nonzero original interior source forces a genuine nonzero interior value
of the constructed solution, independently of any Green-response assumption. -/
theorem nonzero_interior (D : Domain) {f g : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f)
    (hg : ContinuousOn g (frontier D.region))
    {x : ℂ} (hx : x∈D.region) (hfx : f x≠0) :
    ∃y∈D.region, solution D f g y≠0 := by
  by_contra H
  push Not at H
  have he : solution D f g =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    exact H y hy
  have hl := (laplacian_congr_nhds he).self_of_nhds
  have hp := (solve D hc hf hg).2.1 x hx
  rw [hp.2] at hl
  simp only [laplacian_const,Pi.zero_apply] at hl
  exact hfx (neg_eq_zero.mp hl)

end PDELibNextR24.GeneralDomainPoisson
