import PDELibNextR59.Bubble.PhysicalRobinRows

/-! Private PDELib R59 example: the pole `1/2` is interior and off centre.
The test checks a numerical Robin value, its strict sign, and a nonzero
first-order vector of actual reduced rows. -/
noncomputable section
open Metric
namespace PDELibNextR59.Checks.DiskRobin
open PDELibNextR58.DiskProjection (domain domain_region)
open PDELibNextR59.DiskRobinSelection
open PDELibNextR25.PlanarGreenRobin (robin)

def pole : ℂ := ((1/2 : ℝ) : ℂ)

theorem pole_inside : pole ∈ domain.region := by
  rw [domain_region, mem_ball, dist_zero_right]
  norm_num [pole, Complex.norm_real, Real.norm_eq_abs]

theorem offcentre_values : robin domain pole = -Real.log (3/4) / (2*Real.pi) ∧
    0 < robin domain pole ∧ PDELibNextR55.BareLimit.leadingVector domain pole ≠ 0 := by
  have hn : ‖pole‖ < 1 := by norm_num [pole, Complex.norm_real, Real.norm_eq_abs]
  have hne : pole ≠ 0 := by norm_num [pole]
  refine ⟨?_, ?_, ?_⟩
  · rw [physical_robin_eq pole_inside, PDELib.Elliptic.DiskGreen.robin_eq hn]
    norm_num [pole, Complex.norm_real, Real.norm_eq_abs]
  · rw [physical_robin_eq pole_inside]
    exact PDELib.Elliptic.DiskGreen.robin_pos hn hne
  · intro hv
    have hs := (PDELibNextR56.NecessaryCenter.leading_eq_zero_iff domain pole).mp hv
    have hc := (PDELibNextR59.RobinReciprocity.robin_critical_iff domain disk_reciprocal
      ⟨pole, pole_inside⟩).mpr hs
    exact hne (eq_zero_of_robin_critical pole_inside hc)

end PDELibNextR59.Checks.DiskRobin

#print axioms PDELibNextR59.Checks.DiskRobin.pole
#print axioms PDELibNextR59.Checks.DiskRobin.pole_inside
#print axioms PDELibNextR59.Checks.DiskRobin.offcentre_values
