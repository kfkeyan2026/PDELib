module
public import PDELibNextR2.Elliptic.ConformalDirichlet
public import PDELib.Elliptic.DiskPoisson
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Classical inhomogeneous Dirichlet solution on a conformally parametrized domain -/
@[expose] public noncomputable section
open Set Metric InnerProductSpace
namespace PDELib.Elliptic.ConformalDirichlet
local notation "D" => ball (0 : ℂ) 1
local notation "K" => closedBall (0 : ℂ) 1

/-- The Newton potential is evaluated in original physical coordinates. -/
theorem solve_poisson (e : OpenPartialHomeomorph ℂ ℂ) (hK : K ⊆ e.source)
    (he : AnalyticOnNhd ℂ e D) (hinv : AnalyticOnNhd ℂ e.symm (domain e))
    {f g : ℂ → ℝ} (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f)
    (hg : ContinuousOn g (frontier (domain e))) :
    ∃ u : ℂ → ℝ, ContinuousOn u (closure (domain e)) ∧
      (∀ z ∈ domain e, ContDiffAt ℝ 2 u z ∧ Laplacian.laplacian u z = -f z) ∧
      EqOn u g (frontier (domain e)) ∧
      ∀ v : ℂ → ℝ, ContinuousOn v (closure (domain e)) →
        (∀ z ∈ domain e, ContDiffAt ℝ 2 v z ∧ Laplacian.laplacian v z = -f z) →
        EqOn v g (frontier (domain e)) → EqOn v u (closure (domain e)) := by
  let p := DiskPoisson.potential f
  have hp : ContDiff ℝ 2 p := DiskPoisson.contDiff_potential hc hf
  let s := extension e (g-p)
  obtain ⟨(hs : HarmonicContOnCl s (domain e)),hb,hu⟩ := solve e hK he hinv (hg.sub hp.continuous.continuousOn)
  refine ⟨p+s,hp.continuous.continuousOn.add hs.continuousOn,?_,?_,?_⟩
  · intro z hz
    obtain ⟨h₁,h₂⟩ := hs.1 z hz
    exact ⟨hp.contDiffAt.add h₁, by
      rw [hp.contDiffAt.laplacian_add h₁, h₂.self_of_nhds, Pi.zero_apply, add_zero]
      exact DiskPoisson.laplacian_potential hc hf z⟩
  · intro z hz
    change p z + s z = g z
    rw [show s z = g z - p z from hb hz]
    ring
  · intro v hvc hvi hvb
    have hH : HarmonicContOnCl (v-p) (domain e) := by
      refine ⟨fun z hz => ⟨(hvi z hz).1.sub hp.contDiffAt,?_⟩,hvc.sub hp.continuous.continuousOn⟩
      filter_upwards [(isOpen_domain e hK).mem_nhds hz] with y hy
      rw [(hvi y hy).1.laplacian_sub hp.contDiffAt,(hvi y hy).2,show Laplacian.laplacian p y = -f y from DiskPoisson.laplacian_potential hc hf y]
      simp
    have hEq := hu _ hH (fun x hx => by change v x - p x = g x - p x; rw [hvb hx])
    intro x hx
    have h := hEq hx
    change v x - p x = s x at h
    change v x = p x + s x
    linarith

/-- The image of the unit disk under the complex exponential. -/
abbrev exponentialDomain := domain Complex.expOpenPartialHomeomorph

theorem closedDisk_in_strip : K ⊆ Complex.expOpenPartialHomeomorph.source := by
  intro z hz
  have hn : ‖z‖ ≤ 1 := by simpa using (mem_closedBall.mp hz)
  have him := abs_le.mp ((Complex.abs_im_le_norm z).trans hn)
  change -Real.pi < z.im ∧ z.im < Real.pi
  constructor <;> linarith [Real.pi_gt_three]

/-- On the actual curved domain exp(D), the unique continuous-boundary
harmonic extension is analytic in real variables at every interior point. -/
theorem exponential_dirichlet {g : ℂ → ℝ} (hg : ContinuousOn g (frontier exponentialDomain)) :
    ∃ u : ℂ → ℝ, HarmonicContOnCl u exponentialDomain ∧ EqOn u g (frontier exponentialDomain) ∧
      (∀ z ∈ exponentialDomain, AnalyticAt ℝ u z) ∧
      ∀ v : ℂ → ℝ, HarmonicContOnCl v exponentialDomain → EqOn v g (frontier exponentialDomain) →
        EqOn v u (closure exponentialDomain) := by
  let e := Complex.expOpenPartialHomeomorph
  have ha : AnalyticOnNhd ℂ e D := analyticOnNhd_cexp
  have hb : AnalyticOnNhd ℂ e.symm exponentialDomain := by
    rintro _ ⟨x,hx,rfl⟩
    exact analyticAt_clog (e.map_source (closedDisk_in_strip (ball_subset_closedBall hx)))
  obtain ⟨h,hbnd,heq⟩ := solve e closedDisk_in_strip ha hb hg
  exact ⟨_,h,hbnd,fun x hx => HarmonicAt.analyticAt (h.1 x hx),heq⟩

end PDELib.Elliptic.ConformalDirichlet
