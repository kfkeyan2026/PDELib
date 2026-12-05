import PDELibBubble.Reduction
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# The planar mass and weak limit of the Gelfand bubble density

Original PDELib private research increment by OpenAI Codex. The one-dimensional
mass primitive is PDELibBubble.Disk.mass. Polar integration follows the Mathlib
polar-coordinate formula and the pattern of PDELibNextR17.WeightMass. The limit
uses Sébastien Gouëzel's Mathlib peak-function theorem (Apache-2.0).
-/
noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
namespace PDELibNextR59.DiskMass

def density (δ : ℝ) (z : ℂ) : ℝ := 8 * δ^2 / (δ^2 + ‖z‖^2)^2

theorem continuous_density {δ : ℝ} (hδ : 0 < δ) : Continuous (density δ) := by
  unfold density
  fun_prop (disch := intro z; positivity)

theorem density_integrableOn {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    IntegrableOn (density δ) (ball (0 : ℂ) R) := by
  exact ((continuous_density hδ).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ℂ) R)).mono_set ball_subset_closedBall

/-- Actual two-dimensional Lebesgue area integral, for any positive radius. -/
theorem area_mass {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    (∫ z in ball (0 : ℂ) R, density δ z) = 8 * Real.pi * R^2 / (δ^2 + R^2) := by
  classical
  let rad (r : ℝ) := r * (8 * δ^2 / (δ^2 + r^2)^2)
  let cut := (Iio R).indicator rad
  have polar (p : ℝ × ℝ) (hp : 0 < p.1) :
      p.1 • (ball (0 : ℂ) R).indicator (density δ) (Complex.polarCoord.symm p)
        = cut p.1 * (1 : ℝ) := by
    by_cases hr : p.1 < R <;>
      simp [cut, rad, density, Set.indicator, mem_ball, dist_zero_right, abs_of_pos hp, hr, smul_eq_mul]
  have angle : (∫ θ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    simp [two_mul]
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, cut p.1 * (1 : ℝ) := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      exact fun p hp => polar p hp.1
    _ = (∫ r in Ioi 0, cut r) * (2 * Real.pi) := by
      rw [← angle, Measure.volume_eq_prod ℝ ℝ]
      exact setIntegral_prod_mul (μ := volume) (ν := volume) cut (fun _ : ℝ => (1 : ℝ)) _ _
    _ = ∫ r in 0..R, 2 * Real.pi * r *
          (PDELibBubble.Disk.load (δ^2) * Real.exp (PDELibBubble.Disk.profile (δ^2) r 0)) := by
      change (∫ r in Ioi 0, (Iio R).indicator rad r) * _ = _
      rw [setIntegral_indicator measurableSet_Iio, show Ioi (0 : ℝ) ∩ Iio R = Ioo 0 R from rfl,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
        ← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro r _
      dsimp only
      rw [PDELibBubble.Disk.density (sq_pos_of_pos hδ)]
      dsimp [rad, PDELibBubble.Disk.load, PDELibBubble.Disk.radiusSq]
      field_simp [show (1 : ℝ) + δ^2 ≠ 0 by positivity, show δ^2 + r^2 ≠ 0 by positivity]
      ring
    _ = _ := PDELibBubble.Disk.mass (sq_pos_of_pos hδ) R

/-- The normalized density has total limiting mass one on the physical unit disk. -/
private theorem normalized_mass :
    Tendsto (fun δ : ℝ => ∫ z in ball (0 : ℂ) 1, (8 * Real.pi)⁻¹ * density δ z)
      (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun δ : ℝ => 1 / (δ^2 + 1)) 0 := by fun_prop (disch := norm_num)
  have ht : Tendsto (fun δ : ℝ => 1 / (δ^2 + 1)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [integral_const_mul, area_mass hδ (by norm_num)]
  simp only [one_pow, mul_one]
  field_simp [Real.pi_ne_zero]

private theorem away {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) {z : ℂ} (hz : r ≤ ‖z‖) :
    density δ z ≤ 8 * δ^2 / r^4 := by
  have h : r^2 ≤ δ^2 + ‖z‖^2 :=
    ((sq_le_sq₀ hr.le (norm_nonneg z)).2 hz).trans (le_add_of_nonneg_left (sq_nonneg δ))
  have h' := (sq_le_sq₀ (sq_nonneg r) (by positivity : 0 ≤ δ^2 + ‖z‖^2)).2 h
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- Convergence against all real bounded continuous test functions on the plane. -/
theorem test_limit (f : ℂ →ᵇ ℝ) :
    Tendsto (fun δ : ℝ => ∫ z in ball (0 : ℂ) 1, density δ z * f z)
      (𝓝[>] 0) (𝓝 (8 * Real.pi * f 0)) := by
  let c : ℝ := (8 * Real.pi)⁻¹
  let φ := fun (δ : ℝ) (z : ℂ) => c * density δ z
  have hc : 0 < c := by dsimp [c]; positivity
  have pos (δ : ℝ) (z : ℂ) : 0 ≤ φ δ z := by dsimp [φ,density]; positivity
  have peak : ∀ u : Set ℂ, IsOpen u → 0 ∈ u →
      TendstoUniformlyOn φ 0 (𝓝[>] 0) (ball (0 : ℂ) 1 \ u) := by
    intro u hu h0
    obtain ⟨r,hr,hu'⟩ := Metric.isOpen_iff.mp hu 0 h0
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have ht : Tendsto (fun δ : ℝ => c * (8 * δ^2 / r^4)) (𝓝[>] 0) (𝓝 0) := by
      have h : ContinuousAt (fun δ : ℝ => c * (8 * δ^2 / r^4)) 0 := by fun_prop
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const hε] with δ hδ hd z hz
    have hnorm : r ≤ ‖z‖ := by
      by_contra! hn
      exact hz.2 (hu' (by simpa [mem_ball] using hn))
    simpa [Real.dist_eq, abs_of_nonneg (pos δ z)] using
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (away hδ hr hnorm) hc.le) hd :
        φ δ z < ε)
  have htest := tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto
    (μ := (volume : Measure ℂ)) (x₀ := (0 : ℂ)) (φ := φ) (g := fun z => f z)
    (s := ball (0 : ℂ) 1) (t := ball (0 : ℂ) 1)
    measurableSet_ball measurableSet_ball Subset.rfl self_mem_nhdsWithin
    measure_ball_lt_top.ne
    (Filter.Eventually.of_forall fun δ z _ => pos δ z) peak normalized_mass
    (by filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact (continuous_const.mul (continuous_density hδ)).aestronglyMeasurable)
    ((f.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall)
    (f.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hfinal := htest.const_mul (8 * Real.pi)
  convert hfinal using 1
  funext δ
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  change density δ z * f z = 8 * Real.pi * ((c * density δ z) * f z)
  dsimp [c]
  field_simp [Real.pi_ne_zero]

end PDELibNextR59.DiskMass
