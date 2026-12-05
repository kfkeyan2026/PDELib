import PDELibNextR59.Measure.CoupledMass

/-! PDELib private research examples on the physical disk. The nonconstant
Fourier probe tests the original reaction row of an asymmetric coupled system. -/
noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped BoundedContinuousFunction
namespace PDELibNextR59.MeasureExamples
open PDELibNextR58.DiskProjection (domain)
open Coupled.DiskBranch Coupled.Synchronization

def cosineProbe : ℂ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun z : ℂ => Real.cos z.re,
    Real.continuous_cos.comp Complex.continuous_re⟩ 2 <| by
      intro x y
      change |Real.cos x.re - Real.cos y.re| ≤ 2
      exact abs_le.mpr ⟨by linarith [Real.neg_one_le_cos x.re, Real.cos_le_one y.re],
        by linarith [Real.cos_le_one x.re, Real.neg_one_le_cos y.re]⟩

theorem asymmetric_cosine :
    Tendsto (fun δ : ℝ => ∫ z in domain.region,
      (load δ * row Real.exp (3/4) (field δ z) (field δ z)) * Real.cos z.re)
      (𝓝[>] 0) (𝓝 (8 * Real.pi)) := by
  have h := CoupledMass.row_test (3/4) cosineProbe
  simpa [cosineProbe, BoundedContinuousFunction.mkOfBound] using h

theorem half_disk_at_scale_half :
    (∫ z in ball (0 : ℂ) (1/2), DiskMass.density (1/2) z) = 4 * Real.pi := by
  rw [DiskMass.area_mass (by norm_num) (by norm_num)]
  ring

end PDELibNextR59.MeasureExamples
