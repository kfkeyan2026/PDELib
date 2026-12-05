module
public import PDELibNextR4.Elliptic.AnnulusGeometry
public import PDELibNextR4.Elliptic.HarmonicDilation

/-! # Classical Dirichlet problem on a doubly connected planar domain
The two circle traces can be prescribed independently. The construction uses
the disk Poisson solution, geometric dilation, a reflected harmonic function
and the logarithmic harmonic measure separating the two boundaries. -/
@[expose] public noncomputable section
open Set Metric InnerProductSpace Filter
open scoped Topology ComplexConjugate
namespace PDELib.Elliptic.AnnulusDirichlet
local notation "D" => ball (0 : ℂ) 1
local notation "K" => closedBall (0 : ℂ) 1
local notation "S" => sphere (0 : ℂ) 1

/-- Reflection preserves scalar planar harmonicity. -/
theorem harmonic_comp_conj {u : ℂ → ℝ} {z : ℂ} (hu : HarmonicAt u (conj z)) :
    HarmonicAt (u ∘ conj) z := by
  obtain ⟨r,hr,hs⟩ := isOpen_iff.1 (isOpen_setOfPred_harmonicAt (f := u)) (conj z) hu
  obtain ⟨F,hF,heq⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (fun y hy => hs hy)
  let V := (conj : ℂ → ℂ) ⁻¹' ball (conj z) r
  have hn : V ∈ 𝓝 z := Complex.continuous_conj.continuousAt.tendsto (ball_mem_nhds _ hr)
  have hd : DifferentiableOn ℂ (conj ∘ F ∘ conj) V := fun x hx =>
    (differentiableAt_conj_conj_iff.mpr (hF _ hx).differentiableAt).differentiableWithinAt
  apply (harmonicAt_congr_nhds (f₁ := fun x => ((conj ∘ F ∘ conj) x).re) ?_).mp
    (hd.analyticAt hn).harmonicAt_re
  filter_upwards [hn] with x hx
  simpa using heq hx

/-- Kelvin reflection in the inner boundary circle. -/
def reflect (q : ℝ) (z : ℂ) := (q : ℂ)^2 / conj z

theorem reflect_mem_disk {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ∈ closedDomain q) :
    reflect q z ∈ D := by
  apply mem_ball_zero_iff.mpr
  rw [reflect, norm_div, norm_pow, Complex.norm_conj, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
  apply (div_lt_iff₀ (hq.trans_le hz.1)).mpr
  nlinarith [mul_lt_mul_of_pos_left hq1 hq,hz.1]

theorem reflect_inner {q : ℝ} (hq : 0 < q) {z : ℂ} (hz : ‖z‖ = q) : reflect q z = z := by
  have hn : conj z ≠ 0 := by simpa using norm_pos_iff.mp (hz ▸ hq : 0 < ‖z‖)
  apply (div_eq_iff hn).2
  rw [Complex.mul_conj',hz]

theorem reflect_outer {q : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    reflect q z = ((q^2 : ℝ) : ℂ)*z := by
  have hn : conj z ≠ 0 := by simpa using norm_pos_iff.mp (hz ▸ one_pos : 0 < ‖z‖)
  apply (div_eq_iff hn).2
  simp [mul_assoc,Complex.mul_conj',hz]

/-- Extend arbitrary continuous outer data while attaining zero on the inner circle. -/
theorem exists_outer {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {g : ℂ → ℝ} (hg : ContinuousOn g S) :
    ∃ u : ℂ → ℝ, HarmonicContOnCl u (domain q) ∧
      (∀ z, ‖z‖ = q → u z = 0) ∧ ∀ z, ‖z‖ = 1 → u z = g z := by
  let H := DiskDirichlet.solution g
  have hH : HarmonicContOnCl H D := DiskDirichlet.classical_solution hg
  obtain ⟨U,hU,hscale⟩ := HarmonicDilation.exists_solution hH (sq_pos_of_pos hq)
    (show q^2 < 1 by nlinarith [mul_lt_mul_of_pos_left hq1 hq])
  let c := H 0 / Real.log q
  let corr := fun z : ℂ => H 0 - c * Real.log ‖z‖
  let u := fun z : ℂ => U z - U (reflect q z) + corr z
  have hlog := (Real.log_neg hq hq1).ne
  have hc (z : ℂ) (hz : z ≠ 0) : HarmonicAt corr z :=
    (harmonicAt_const (H 0)).sub ((analyticAt_id.harmonicAt_log_norm hz).const_smul (c := c))
  have href {z : ℂ} (hz : z ≠ 0) : ContinuousAt (reflect q) z := by
    apply continuousAt_const.div Complex.continuous_conj.continuousAt
    simpa using hz
  have hhc : ContinuousOn U K := by simpa [closure_ball _ one_ne_zero] using hU.2
  refine ⟨u,⟨?_,?_⟩,?_,?_⟩
  · intro z hz
    have hn := norm_pos_iff.mp (hq.trans hz.1)
    have hu : HarmonicAt U (reflect q z) := hU.1 _ (reflect_mem_disk hq hq1 ⟨hz.1.le,hz.2.le⟩)
    have hr : HarmonicAt (fun x => U (reflect q x)) z := by
      apply harmonic_comp_conj (u := U ∘ (fun y => (q : ℂ)^2 / y))
      apply ConformalDirichlet.harmonic_comp (a := fun y : ℂ => (q : ℂ)^2 / y) (z := conj z) hu
        (analyticAt_const.div analyticAt_id ?_)
      simpa using hn
    exact ((hU.1 _ (mem_ball_zero_iff.mpr hz.2)).sub hr).add (hc _ hn)
  · rw [closure_domain hq hq1]
    intro z hz
    have hn := norm_pos_iff.mp (hq.trans_le hz.1)
    have h1 := hhc.mono (show closedDomain q ⊆ K from fun w hw => mem_closedBall_zero_iff.mpr hw.2)
    have h2 : ContinuousWithinAt (U ∘ reflect q) (closedDomain q) z := ((hU.1 _ (reflect_mem_disk hq hq1 hz)).1.continuousAt.comp (href hn)).continuousWithinAt
    exact ((h1 z hz).sub h2).add (hc _ hn).1.continuousAt.continuousWithinAt
  · intro z hz
    simp only [u,reflect_inner hq hz,sub_self,zero_add,corr,hz,c]
    field_simp [hlog]
    ring
  · intro z hz
    have hz' : z ∈ S := by simpa [mem_sphere] using hz
    have hs := hscale z (sphere_subset_closedBall hz')
    simp only [u,reflect_outer hz,corr,hz,Real.log_one,mul_zero,sub_zero]
    rw [hs,sub_add_cancel]
    exact DiskDirichlet.solution_boundary g hz'

/-- Independent continuous inner and outer traces have a classical harmonic
extension, including continuity on both closed-annulus boundary components. -/
theorem exists_two_traces {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {g f : ℂ → ℝ}
    (hg : ContinuousOn g S) (hf : ContinuousOn f (sphere 0 q)) :
    ∃ u : ℂ → ℝ, HarmonicContOnCl u (domain q) ∧
      EqOn u f (sphere 0 q) ∧ EqOn u g S := by
  have hsq {z : ℂ} (hz : z ∈ S) : swap q z ∈ sphere 0 q := by
    have h : ‖z‖ = 1 := by simpa using mem_sphere.mp hz
    simp [norm_swap hq,h]
  have htrace : ContinuousOn (f ∘ swap q) S := hf.comp (fun z hz =>
    (analytic_swap (norm_pos_iff.mp (show 0 < ‖z‖ by
      have : ‖z‖ = 1 := by simpa using mem_sphere.mp hz
      rw [this]; exact one_pos))).continuousAt.continuousWithinAt) (fun _ hz => hsq hz)
  obtain ⟨u,hu,hui,huo⟩ := exists_outer hq hq1 hg
  obtain ⟨v,hv,hvi,hvo⟩ := exists_outer hq hq1 htrace
  refine ⟨u + v ∘ swap q,⟨fun z hz => (hu.1 z hz).add (ConformalDirichlet.harmonic_comp
    (hv.1 _ (swap_mem hq hz)) (analytic_swap (norm_pos_iff.mp (hq.trans hz.1)))),?_⟩,?_,?_⟩
  · refine hu.2.add (hv.2.comp (fun z hz => ?_) ?_)
    · rw [closure_domain hq hq1] at hz
      exact (analytic_swap (norm_pos_iff.mp (hq.trans_le hz.1))).continuousAt.continuousWithinAt
    · intro z hz
      rw [closure_domain hq hq1] at hz ⊢
      exact swap_mem_closed hq hz
  · intro z hz
    have h : ‖z‖ = q := by simpa using mem_sphere.mp hz
    have hh : ‖swap q z‖ = 1 := by simp [norm_swap hq,h,hq.ne']
    simp [hui z h,hvo _ hh,swap_swap hq]
  · intro z hz
    have h : ‖z‖ = 1 := by simpa using mem_sphere.mp hz
    have hh : ‖swap q z‖ = q := by simp [norm_swap hq,h]
    simp [huo z h,hvi _ hh]

end PDELib.Elliptic.AnnulusDirichlet
