import PDELibNextR58.Bubble.DiskProjection

/-!
# Positivity and concentration properties of the actual disk projection

Original private PDELib R58 implementation by OpenAI Codex /concentration_r58.
The function below is the already constructed Perron projection, identified in
DiskProjection with the accepted radial Gelfand solution. This file proves its
interior positivity, central blow-up and vanishing nonlinear source away from
the centre. It does not claim convergence of source measures or a total mass
identity. Existing PDELib, Mathlib and DifferentialGeometry author credits are
retained. Personal research use only; no external release.
-/
noncomputable section
open Set Metric Filter Topology
namespace PDELibNextR58.DiskConcentration
open PDELibNextR7.MovingProjection PDELibNextR58.DiskProjection

/-- The same physical projection, expressed through the actual distance. -/
theorem projected_formula (a : ℝ) {z : ℂ} (hz : z ∈ closure domain.region) :
    projected domain a 0 z = 2 * Real.log (1 + a) - 2 * Real.log (a + ‖z‖^2) := by
  rw [projected, regularLift_eq_zero hz, error_eq a hz]
  simp only [core, sqDist, sub_zero, add_zero]
  ring

/-- Strict positivity holds throughout the open physical disk. -/
theorem projected_pos {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ domain.region) :
    0 < projected domain a 0 z := by
  have hn : ‖z‖ < 1 := by simpa using hz
  have hn0 := norm_nonneg z
  have hs : ‖z‖^2 < 1 := by nlinarith
  have hl := Real.log_lt_log (by positivity : 0 < a + ‖z‖^2)
    (show a + ‖z‖^2 < 1 + a by linarith)
  rw [projected_formula a (subset_closure hz)]
  linarith

theorem centre_value (a : ℝ) :
    projected domain a 0 0 = 2 * Real.log (1 + a) - 2 * Real.log a := by
  simpa using projected_formula a zero_mem_closure

/-- The centre realizes the maximum on the actual closed disk. -/
theorem le_centre {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ closure domain.region) :
    projected domain a 0 z ≤ projected domain a 0 0 := by
  have hl := Real.log_le_log ha (le_add_of_nonneg_right (sq_nonneg ‖z‖))
  rw [projected_formula a hz, centre_value]
  linarith

/-- The actual exact-load branch has load tending to zero. -/
theorem load_tends_zero :
    Tendsto (fun δ : ℝ => PDELibBubble.Disk.load (δ^2)) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun δ : ℝ => PDELibBubble.Disk.load (δ^2)) 0 := by
    unfold PDELibBubble.Disk.load
    fun_prop (disch := norm_num)
  simpa [PDELibBubble.Disk.load] using h.tendsto

/-- Central values diverge along positive physical scales, on the same domain. -/
theorem centre_tends_atTop :
    Tendsto (fun δ : ℝ => projected domain (δ^2) 0 0) (𝓝[>] 0) atTop := by
  have hc : Tendsto (fun δ : ℝ => 2 * Real.log (1 + δ^2)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun δ : ℝ => 2 * Real.log (1 + δ^2)) 0 := by
      fun_prop (disch := norm_num)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hd := Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg
    (by norm_num : (-4 : ℝ) < 0)
  convert hc.add_atTop hd using 1
  ext δ
  rw [centre_value, Real.log_pow]
  norm_num
  ring

/-- Uniform decay of the actual nonlinear source outside any fixed centre ball.
The bound is independent of the point in the closed disk. -/
theorem source_away_bound {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) {z : ℂ}
    (hz : z ∈ closure domain.region) (hrz : r ≤ ‖z‖) :
    0 ≤ PDELibBubble.Disk.load (δ^2) * Real.exp (projected domain (δ^2) 0 z) ∧
      PDELibBubble.Disk.load (δ^2) * Real.exp (projected domain (δ^2) 0 z)
        ≤ 8 * δ^2 / r^4 := by
  rw [source_eq (sq_pos_of_pos hδ) hz]
  simp only [sqDist, sub_zero]
  have hs : r^2 ≤ ‖z‖^2 := (sq_le_sq₀ hr.le (norm_nonneg z)).2 hrz
  have hd : r^4 ≤ (δ^2 + ‖z‖^2)^2 := by
    have hh : r^2 ≤ δ^2 + ‖z‖^2 := le_trans hs (le_add_of_nonneg_left (sq_nonneg δ))
    have h := (sq_le_sq₀ (sq_nonneg r) (by positivity : 0 ≤ δ^2 + ‖z‖^2)).2 hh
    nlinarith
  constructor
  · positivity
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) hd

/-- At every fixed noncentral point, the actual nonlinear source vanishes. -/
theorem source_tends_zero {z : ℂ} (hz : z ∈ closure domain.region) (hne : z ≠ 0) :
    Tendsto (fun δ : ℝ => PDELibBubble.Disk.load (δ^2) *
      Real.exp (projected domain (δ^2) 0 z)) (𝓝[>] 0) (𝓝 0) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hne
  have hb : Tendsto (fun δ : ℝ => 8 * δ^2 / ‖z‖^4) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun δ : ℝ => 8 * δ^2 / ‖z‖^4) 0 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  apply squeeze_zero' _ _ hb
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (source_away_bound hδ hn hz le_rfl).1
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (source_away_bound hδ hn hz le_rfl).2

end PDELibNextR58.DiskConcentration
