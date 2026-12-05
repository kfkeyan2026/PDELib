module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Tactic

/-! # The classical Dirichlet problem on the unit disk

The Poisson integral of continuous real boundary data is harmonic inside the
disk and attains its data continuously. Affine harmonic barriers at each
boundary point establish boundary attainment. The Poisson representation also
gives uniqueness on the closed disk. 
单位圆周上的连续实函数通过 Poisson 积分唯一地调和延拓到圆盘。
-/

@[expose] public noncomputable section
open Complex InnerProductSpace Metric Real Set Filter
open scoped Topology ComplexConjugate

namespace PDELib.Elliptic.DiskDirichlet

local notation "D" => ball (0 : ℂ) 1
local notation "S" => sphere (0 : ℂ) 1

/-- Poisson integral in the disk, with the given trace on the circle. -/
def solution (g : ℂ → ℝ) (w : ℂ) : ℝ := by
  classical
  exact if w ∈ D then circleAverage (poissonKernel 0 w • g) 0 1 else g w

theorem solution_boundary (g : ℂ → ℝ) : EqOn (solution g) g S := by
  intro z hz
  simp [solution, show z ∉ D by simp [mem_ball, mem_sphere.mp hz]]

private theorem integrable_weighted {w : ℂ} (hw : w ∈ D) {g : ℂ → ℝ} (hg : ContinuousOn g S) :
    CircleIntegrable (poissonKernel 0 w • g) 0 1 := by
  apply ContinuousOn.circleIntegrable (by norm_num)
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  apply ContinuousOn.smul _ hg
  have hh := continuousOn_herglotzRieszKernel_sphere (R := (1 : ℝ))
    (c := (0 : ℂ)) (w := w) (by simpa [mem_sphere] using (mem_ball.mp hw).ne)
  exact Complex.continuous_re.comp_continuousOn (by simpa using hh)

/-- Positivity of the kernel transfers inequalities of boundary data into the disk. -/
theorem solution_mono {f g : ℂ → ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (h : ∀ z ∈ S, f z ≤ g z) {w : ℂ} (hw : w ∈ D) : solution f w ≤ solution g w := by
  simp only [solution, ite_eq_left hw]
  apply circleAverage_mono (integrable_weighted hw hf) (integrable_weighted hw hg)
  intro z hz
  have hz' : z ∈ S := by simpa using hz
  have hn : ‖z‖ = 1 := by simpa using mem_sphere.mp hz'
  have hn' : ‖w‖ < 1 := by simpa using mem_ball.mp hw
  have hk : 0 ≤ poissonKernel 0 w z := by
    rw [poissonKernel_def]
    simp only [sub_zero, hn]
    exact div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (h z hz') hk

theorem harmonic_solution {g : ℂ → ℝ} (hg : ContinuousOn g S) : HarmonicOnNhd (solution g) D := by
  intro z hz
  have hgi : CircleIntegrable (fun w => (g w : ℂ)) 0 1 :=
    (Complex.continuous_ofReal.comp_continuousOn hg).circleIntegrable (by norm_num)
  have hana := analyticOnNhd_circleAverage_herglotzRieszKernel_smul hgi
  have outside (x : ℂ) (hx : x ∈ D) : x ∈ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := by
    simpa [mem_sphere] using (mem_ball.mp hx).ne
  apply (harmonicAt_congr_nhds (f₂ := fun w =>
    (circleAverage (fun ξ ↦ herglotzRieszKernel 0 w ξ • (g ξ : ℂ)) 0 1).re) _).2
  · exact (hana z (outside z hz)).harmonicAt_re
  · filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp only [solution, ite_eq_left hw, poissonKernel_eq_re_herglotzRieszKernel]
    exact (re_circleAverage_herglotzRieszKernel_smul (hg.circleIntegrable (by norm_num)) (outside w hw)).symm

private def barrier (ζ : ℂ) (a b : ℝ) (z : ℂ) := a + b * (1 - (z * conj ζ).re)

private theorem continuous_barrier (ζ : ℂ) (a b : ℝ) : Continuous (barrier ζ a b) := by
  unfold barrier
  fun_prop

private theorem solution_barrier (ζ : ℂ) (a b : ℝ) {w : ℂ} (hw : w ∈ D) :
    solution (barrier ζ a b) w = barrier ζ a b w := by
  rw [solution, ite_eq_left hw]
  apply HarmonicOnNhd.circleAverage_poissonKernel_smul _ hw
  intro z _
  have h : AnalyticAt ℂ (fun y : ℂ => (a : ℂ) + (b : ℂ) * (1 - y * conj ζ)) z := by fun_prop
  unfold barrier
  simpa [Complex.mul_re] using h.harmonicAt_re

private theorem barrier_on_sphere {ζ z : ℂ} (hζ : ζ ∈ S) (hz : z ∈ S) (a b : ℝ) :
    barrier ζ a b z = a + b * (dist z ζ ^ 2 / 2) := by
  have hn (x : ℂ) (hx : x ∈ S) : Complex.normSq x = 1 := by
    rw [Complex.normSq_eq_norm_sq, show ‖x‖ = 1 by simpa using mem_sphere.mp hx]
    norm_num
  simp only [barrier, dist_eq_norm, Complex.sq_norm, Complex.normSq_sub, hn z hz, hn ζ hζ]
  ring

private theorem boundary_barriers {g : ℂ → ℝ} (hg : ContinuousOn g S) {ζ : ℂ} (hζ : ζ ∈ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ z ∈ S, barrier ζ (g ζ - ε) (-B) z ≤ g z ∧ g z ≤ barrier ζ (g ζ + ε) B z := by
  obtain ⟨δ, hδ, hnear⟩ := (Metric.continuousWithinAt_iff.mp (hg ζ hζ)) ε hε
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).bddAbove_image ((hg.sub continuousOn_const).abs :
    ContinuousOn (fun z => |g z - g ζ|) S)
  let B := 2 * max M 0 / δ ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, fun z hz => ?_⟩
  rw [barrier_on_sphere hζ hz, barrier_on_sphere hζ hz]
  have hbound : |g z - g ζ| ≤ ε + B * (dist z ζ ^ 2 / 2) := by
    by_cases hx : dist z ζ < δ
    · exact (show |g z - g ζ| < ε by simpa [Real.dist_eq] using hnear hz hx).le.trans
        (by nlinarith [mul_nonneg hB (sq_nonneg (dist z ζ))])
    · have h1 : |g z - g ζ| ≤ max M 0 := (hM ⟨z, hz, rfl⟩).trans (le_max_left ..)
      have h2 : B * δ ^ 2 = 2 * max M 0 := by dsimp [B]; field_simp
      have h3 := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [dist_nonneg (x := z) (y := ζ)]) (le_of_not_gt hx)) hB
      linarith
  obtain ⟨h₁, h₂⟩ := abs_le.mp hbound
  constructor <;> linarith

/-- The Poisson integral extends continuously to the closed disk and is
classically harmonic on the open disk. -/
theorem classical_solution {g : ℂ → ℝ} (hg : ContinuousOn g S) :
    HarmonicContOnCl (solution g) D := by
  refine ⟨harmonic_solution hg, ?_⟩
  rw [closure_ball _ (by norm_num)]
  intro ζ hζ
  by_cases hi : ζ ∈ D
  · exact ((harmonic_solution hg ζ hi).1.continuousAt).continuousWithinAt
  have hs : ζ ∈ S := mem_sphere.mpr (le_antisymm (mem_closedBall.mp hζ) (not_lt.mp hi))
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨B, hh⟩ := boundary_barriers hg hs (half_pos hε)
  let lo := barrier ζ (g ζ - ε / 2) (-B)
  let up := barrier ζ (g ζ + ε / 2) B
  have hval (a b : ℝ) : barrier ζ a b ζ = a := by simp [barrier_on_sphere hs hs]
  have hlo : ∀ᶠ z in 𝓝 ζ, g ζ - ε < lo z :=
    (continuous_barrier ζ _ _).continuousAt.eventually (Ioi_mem_nhds (by
      change g ζ - ε < barrier ζ (g ζ - ε / 2) (-B) ζ
      rw [hval]; linarith))
  have hup : ∀ᶠ z in 𝓝 ζ, up z < g ζ + ε :=
    (continuous_barrier ζ _ _).continuousAt.eventually (Iio_mem_nhds (by
      change barrier ζ (g ζ + ε / 2) B ζ < g ζ + ε
      rw [hval]; linarith))
  obtain ⟨δ, hδ, hhδ⟩ := Metric.mem_nhds_iff.mp (hlo.and hup)
  refine ⟨δ, hδ, fun z hz hdist => ?_⟩
  have hbounds : lo z ≤ solution g z ∧ solution g z ≤ up z := by
    by_cases hin : z ∈ D
    · constructor
      · exact (solution_barrier ζ _ _ hin).symm.le.trans (solution_mono
          (continuous_barrier ..).continuousOn hg (fun x hx => (hh x hx).1) hin)
      · exact (solution_mono hg (continuous_barrier ..).continuousOn (fun x hx => (hh x hx).2)
          hin).trans (solution_barrier ζ _ _ hin).le
    · have hzs : z ∈ S := mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz) (not_lt.mp hin))
      rw [solution_boundary g hzs]
      exact hh z hzs
  have hclose := hhδ (mem_ball.mpr hdist)
  rw [solution_boundary g hs, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hclose.1, hbounds.1], by linarith [hclose.2, hbounds.2]⟩

/-- The trace determines a harmonic function uniquely on the entire closed disk. -/
theorem eqOn_solution {g v : ℂ → ℝ} (hv : HarmonicContOnCl v D) (htrace : EqOn v g S) :
    EqOn v (solution g) (closedBall 0 1) := by
  intro w hw
  by_cases hi : w ∈ D
  · rw [solution, ite_eq_left hi, ← hv.circleAverage_poissonKernel_smul hi]
    apply circleAverage_congr_sphere
    intro z hz
    dsimp
    rw [htrace (by simpa using hz)]
  · have hs : w ∈ S := mem_sphere.mpr (le_antisymm (mem_closedBall.mp hw) (not_lt.mp hi))
    rw [solution_boundary g hs, htrace hs]

/-- Classical existence and uniqueness for arbitrary continuous boundary traces. -/
theorem exists_dirichlet {g : ℂ → ℝ} (hg : ContinuousOn g S) :
    ∃ u : ℂ → ℝ, HarmonicContOnCl u D ∧ EqOn u g S ∧
      ∀ v : ℂ → ℝ, HarmonicContOnCl v D → EqOn v g S → EqOn v u (closedBall 0 1) :=
  ⟨solution g, classical_solution hg, solution_boundary g, fun _ => eqOn_solution⟩

end PDELib.Elliptic.DiskDirichlet
