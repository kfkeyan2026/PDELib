import PDELibNextR59.Measure.SelectedMeasure
import PDELibNextR59.Coupled.DiskBranch

/-! Each physical reaction row on the explicit coupled branch has one atom of mass
8π. Original PDELib private research formalization. It uses R58's calibrated
disk solution and the R59 source concentration and coupled-system results. -/
noncomputable section
open Filter Set MeasureTheory Metric Topology
open scoped BoundedContinuousFunction
namespace PDELibNextR59.CoupledMass
open Coupled.DiskBranch Coupled.Synchronization
open PDELibNextR58.DiskProjection (domain)

private theorem row_source {δ : ℝ} (hδ : 0 < δ) (a : ℝ) {z : ℂ}
    (hz : z ∈ domain.region) :
    load δ * row Real.exp a (field δ z) (field δ z) = DiskMass.density δ z := by
  rw [row_diag, load, field,
    PDELibNextR58.DiskProjection.source_eq (sq_pos_of_pos hδ) (subset_closure hz)]
  simp [DiskMass.density, PDELibNextR7.MovingProjection.sqDist]

theorem row_test (a : ℝ) (f : ℂ →ᵇ ℝ) :
    Tendsto (fun δ : ℝ => ∫ z in domain.region,
        (load δ * row Real.exp a (field δ z) (field δ z)) * f z)
      (𝓝[>] 0) (𝓝 (8 * Real.pi * f 0)) := by
  apply (DiskMass.test_limit f).congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  exact congrArg (fun v : ℝ => v * f z) (row_source hδ a hz).symm

/-- Both original rows concentrate on the same family of genuine classical
solutions; the row weights and the two bounded continuous tests are independent. -/
theorem both_rows (a b : ℝ) (f g : ℂ →ᵇ ℝ) :
    (∀ δ : ℝ, 0 < δ → IsDirichletPair a b (load δ) (field δ) (field δ)) ∧
    Tendsto (fun δ : ℝ => ∫ z in domain.region,
      (load δ * row Real.exp a (field δ z) (field δ z)) * f z)
      (𝓝[>] 0) (𝓝 (8 * Real.pi * f 0)) ∧
    Tendsto (fun δ : ℝ => ∫ z in domain.region,
      (load δ * row Real.exp b (field δ z) (field δ z)) * g z)
      (𝓝[>] 0) (𝓝 (8 * Real.pi * g 0)) :=
  ⟨fun _ h => isDirichletPair a b h, row_test _ _, row_test _ _⟩

end PDELibNextR59.CoupledMass
