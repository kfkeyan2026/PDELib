module
public import PDELibNextR2.Elliptic.ConformalDirichlet
public import PDELib.Elliptic.HarmonicComparison
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Boundary geometry and harmonic barriers on a circular annulus -/
@[expose] public noncomputable section
open Set Metric InnerProductSpace Filter
open scoped Topology ComplexConjugate
namespace PDELib.Elliptic.AnnulusDirichlet

/-- Open planar annulus with outer radius one. -/
def domain (q : ℝ) : Set ℂ := {z | q < ‖z‖ ∧ ‖z‖ < 1}
/-- Closed planar annulus with outer radius one. -/
def closedDomain (q : ℝ) : Set ℂ := {z | q ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

theorem isOpen_domain (q : ℝ) : IsOpen (domain q) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem closure_domain {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    closure (domain q) = closedDomain q := by
  refine Subset.antisymm (closure_minimal (fun z hz => ⟨hz.1.le,hz.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))) ?_
  let B := ball (0 : ℂ) 1
  let C := (closedBall (0 : ℂ) q)ᶜ
  have hB : IsOpen B := isOpen_ball
  have hC : IsOpen C := isClosed_closedBall.isOpen_compl
  have hEq : domain q = B ∩ C := by
    ext x
    simp [domain,B,C,and_comm]
  rw [hEq]
  intro z hz
  by_cases h : ‖z‖ < 1
  · apply hB.inter_closure
    refine ⟨mem_ball_zero_iff.mpr h,?_⟩
    simpa [C,closure_compl,interior_closedBall _ hq.ne',mem_ball_zero_iff] using hz.1
  · rw [inter_comm]
    apply hC.inter_closure
    refine ⟨?_,?_⟩
    · simpa [C,mem_closedBall_zero_iff] using hq1.trans_le (le_of_not_gt h)
    · simpa [B,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] using hz.2

theorem frontier_domain {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    frontier (domain q) = {z | ‖z‖ = q ∨ ‖z‖ = 1} := by
  rw [frontier, closure_domain hq hq1, (isOpen_domain q).interior_eq]
  ext z
  change ((q ≤ ‖z‖ ∧ ‖z‖ ≤ 1) ∧ ¬(q < ‖z‖ ∧ ‖z‖ < 1)) ↔ _
  change _ ↔ ‖z‖ = q ∨ ‖z‖ = 1
  grind

theorem isCompact_closure {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    IsCompact (closure (domain q)) := by
  apply (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
  intro z hz
  rw [closure_domain hq hq1] at hz
  exact mem_closedBall_zero_iff.mpr hz.2

/-- Holomorphic circle inversion, interchanging the boundary components. -/
def swap (q : ℝ) (z : ℂ) := (q : ℂ) / z

theorem norm_swap {q : ℝ} (hq : 0 < q) (z : ℂ) : ‖swap q z‖ = q / ‖z‖ := by
  simp [swap, Complex.norm_real, Real.norm_eq_abs,abs_of_pos hq]

theorem swap_swap {q : ℝ} (hq : 0 < q) (z : ℂ) : swap q (swap q z) = z := by
  simp [swap,Complex.ofReal_ne_zero.mpr hq.ne']

theorem swap_mem_closed {q : ℝ} (hq : 0 < q) {z : ℂ} (hz : z ∈ closedDomain q) :
    swap q z ∈ closedDomain q := by
  change q ≤ ‖swap q z‖ ∧ ‖swap q z‖ ≤ 1
  rw [norm_swap hq]
  have hp := hq.trans_le hz.1
  exact ⟨(le_div_iff₀ hp).2 (by nlinarith [mul_le_mul_of_nonneg_left hz.2 hq.le]),
    (div_le_iff₀ hp).2 (by simpa using hz.1)⟩

theorem swap_mem {q : ℝ} (hq : 0 < q) {z : ℂ} (hz : z ∈ domain q) :
    swap q z ∈ domain q := by
  change q < ‖swap q z‖ ∧ ‖swap q z‖ < 1
  rw [norm_swap hq]
  have hp := hq.trans hz.1
  exact ⟨(lt_div_iff₀ hp).2 (by nlinarith [mul_lt_mul_of_pos_left hz.2 hq]),
    (div_lt_iff₀ hp).2 (by simpa using hz.1)⟩

theorem analytic_swap {q : ℝ} {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (swap q) z :=
  analyticAt_const.div analyticAt_id hz

/-- The affine harmonic support function at a point of the unit circle. -/
def support (p : ℂ) (z : ℂ) : ℝ := 1 - (z * conj p).re

theorem harmonic_support (p z : ℂ) : HarmonicAt (support p) z :=
  (harmonicAt_const 1).sub ((analyticAt_id.mul analyticAt_const).harmonicAt_re)

theorem support_self {p : ℂ} (hp : ‖p‖ = 1) : support p p = 0 := by
  simp [support,Complex.mul_conj',hp]

theorem support_pos {p z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ ≤ 1) (hne : z ≠ p) :
    0 < support p z := by
  have hs := Complex.normSq_sub z p
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hp] at hs
  have hnorm : 0 < ‖z-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  unfold support
  nlinarith [sq_pos_of_pos hnorm, pow_le_one₀ (n := 2) (norm_nonneg z) hz]

/-- Every point on either boundary component has an explicit harmonic barrier,
continuous on the closed annulus and strictly positive away from that point. -/
theorem exists_barrier {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {p : ℂ}
    (hp : p ∈ frontier (domain q)) :
    ∃ b : ℂ → ℝ, HarmonicContOnCl b (domain q) ∧ b p = 0 ∧
      ∀ z ∈ closedDomain q, z ≠ p → 0 < b z := by
  rw [frontier_domain hq hq1] at hp
  rcases hp with hp | hp
  · have hp' : ‖swap q p‖ = 1 := by rw [norm_swap hq,hp,div_self hq.ne']
    refine ⟨support (swap q p) ∘ swap q, ⟨fun z hz => ConformalDirichlet.harmonic_comp
      (harmonic_support _ _) (analytic_swap (norm_pos_iff.mp (hq.trans hz.1))), ?_⟩,
      support_self hp', ?_⟩
    · intro z hz
      rw [closure_domain hq hq1] at hz
      exact ((show Continuous (support (swap q p)) by unfold support; fun_prop).continuousAt.comp
        (analytic_swap (norm_pos_iff.mp (hq.trans_le hz.1))).continuousAt).continuousWithinAt
    · intro z hz hne
      apply support_pos hp' (swap_mem_closed hq hz).2
      exact fun h => hne (by simpa only [swap_swap hq] using congrArg (swap q) h)
  · exact ⟨support p, ⟨fun z _ => harmonic_support p z,
      (show Continuous (support p) by unfold support; fun_prop).continuousOn⟩,
      support_self hp, fun _ hz hne => support_pos hp hz.2 hne⟩

end PDELib.Elliptic.AnnulusDirichlet
