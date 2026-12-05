module
public import PDELib.Elliptic.DiskDirichlet
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! # A geometric dilation equation for disk-harmonic functions
The analytic primitive need only be defined on the open disk. All terms of the
correction series are evaluated on a fixed compact subdisk, even at boundary
points of the original closed disk. -/
@[expose] public noncomputable section
open Set Metric InnerProductSpace Filter
open scoped Topology ComplexConjugate
namespace PDELib.Elliptic.HarmonicDilation
local notation "D" => ball (0 : ℂ) 1
local notation "K" => closedBall (0 : ℂ) 1

/-- For a real harmonic function continuous on the closed unit disk and a strict
positive contraction, solve the centered dilation equation on the closed disk. -/
theorem exists_solution {H : ℂ → ℝ} (hH : HarmonicContOnCl H D)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ U : ℂ → ℝ, HarmonicContOnCl U D ∧
      ∀ z ∈ K, U z - U ((r : ℂ)*z) = H z - H 0 := by
  obtain ⟨F, hF, heq⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hH.1
  let K' := closedBall (0 : ℂ) r
  have hsub : K' ⊆ D := closedBall_subset_ball hr1
  have hder : ContinuousOn (deriv F) K' := fun x hx =>
    ((hF x (hsub hx)).deriv.continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hder
  have h0 : (0 : ℂ) ∈ K' := mem_closedBall_self hr.le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 h0)
  have hLip (w : ℂ) (hw : w ∈ K') : ‖F w - F 0‖ ≤ C * ‖w‖ := by
    simpa using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hF x (hsub hx)).differentiableAt) hC
      (convex_closedBall (0 : ℂ) r) h0 hw
  let arg (n : ℕ) (z : ℂ) := (r : ℂ)^(n+1)*z
  let t (n : ℕ) (z : ℂ) := F (arg n z) - F 0
  have hnorm (n : ℕ) (z : ℂ) : ‖arg n z‖ = r^(n+1)*‖z‖ := by
    simp [arg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have harg (n : ℕ) {z : ℂ} (hz : z ∈ K) : arg n z ∈ K' := by
    apply mem_closedBall_zero_iff.mpr
    rw [hnorm, pow_succ]
    calc
      r^n * r * ‖z‖ ≤ r^n*r*1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (by positivity)
      _ ≤ r := by simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (n := n) hr.le hr1.le) hr.le
  have ht (n : ℕ) {z : ℂ} (hz : z ∈ K) : ‖t n z‖ ≤ C*r^n := by
    refine (hLip _ (harg n hz)).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [hnorm, pow_succ]
    calc
      r^n * r * ‖z‖ ≤ r^n*r*1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (by positivity)
      _ ≤ r^n := by nlinarith [mul_le_mul_of_nonneg_left hr1.le (pow_nonneg hr.le n)]
  have hgeom : Summable (fun n : ℕ => C * r^n) := (summable_geometric_of_lt_one hr.le hr1).mul_left C
  let V (z : ℂ) := ∑' n, t n z
  have htc (n : ℕ) : ContinuousOn (t n) K := 
    (hF.continuousOn.comp (show ContinuousOn (arg n) K by dsimp [arg]; fun_prop) (fun _ hz => hsub (harg n hz))).sub continuousOn_const
  have hc : ContinuousOn V K := continuousOn_tsum htc hgeom (fun n _ hz => ht n hz)
  have htd (n : ℕ) : DifferentiableOn ℂ (t n) D :=
    (hF.differentiableOn.comp (show DifferentiableOn ℂ (arg n) D by dsimp [arg]; fun_prop) (fun _ hz => hsub (harg n (ball_subset_closedBall hz)))).sub (differentiableOn_const _)
  have hd : DifferentiableOn ℂ V D := Complex.differentiableOn_tsum_of_summable_norm hgeom htd isOpen_ball
    (fun n _ hz => ht n (ball_subset_closedBall hz))
  refine ⟨fun z => H z + (V z).re, ⟨fun z hz => (hH.1 z hz).add ((hd.analyticAt (isOpen_ball.mem_nhds hz)).harmonicAt_re),
    hH.2.add (Complex.continuous_re.comp_continuousOn (by simpa [closure_ball _ one_ne_zero] using hc))⟩, ?_⟩
  intro z hz
  have hsum : Summable (fun n => t n z) := hgeom.of_norm_bounded (fun n => ht n hz)
  have hshift : V z = (F ((r : ℂ)*z) - F 0) + V ((r : ℂ)*z) := by
    change (∑' n, t n z) = _
    rw [hsum.tsum_eq_zero_add]
    congr 1
    · simp [t, arg]
    · apply tsum_congr
      intro n
      change F (((r:ℂ)^((n+1)+1))*z)-F 0 = F (((r:ℂ)^(n+1))*((r:ℂ)*z))-F 0
      rw [pow_succ (r:ℂ) (n+1), mul_assoc]
  have h0' := heq (hsub h0)
  have hrz : (r : ℂ)*z ∈ D := by simpa [arg] using hsub (harg 0 hz)
  have he := congrArg Complex.re hshift
  simp only [Complex.add_re, Complex.sub_re, heq hrz, h0'] at he
  linarith

end PDELib.Elliptic.HarmonicDilation
