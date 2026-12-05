import PDELibNextR59.Bubble.RobinReciprocity
import PDELibNextR58.Bubble.DiskProjection
import PDELibNextR7.Reduction.DiskRobinTilt

/-!
# The actual Perron lift and limiting centres for arbitrary poles in the disk

R58 computes the projected bubble at the centre. Here the pole runs through
the *entire* open disk. Boundary cancellation identifies the actual harmonic
lift with the explicit reflected-pole field on the closed disk; in particular
the R25 Green and Robin functions agree with the earlier disk kernels. Along
every admissible moving-centre family whose actual multipliers vanish, any
interior limiting centre must be the origin.

Original private PDELib contribution using the project authors' disk Green
kernel, Dirichlet comparison, Robin differentiation and moving-centre theorems.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter InnerProductSpace
open scoped Topology RealInnerProductSpace
namespace PDELibNextR59.DiskRobinSelection
open PDELib.Elliptic
open PDELibNextR7.MovingProjection
open PDELibNextR58.DiskProjection (domain domain_region domain_closure norm_boundary)
open PDELibNextR59.RobinReciprocity
local instance : NormedAddCommGroup C(closure domain.region, ℝ) := inferInstance
local instance : NormedSpace ℝ C(closure domain.region, ℝ) := inferInstance

private theorem inside_norm {a : ℂ} (ha : a ∈ domain.region) : ‖a‖ < 1 := by
  simpa [domain_region, mem_ball, dist_zero_right] using ha

private theorem closed_norm {z : ℂ} (hz : z ∈ closure domain.region) : ‖z‖ ≤ 1 := by
  rw [domain_closure] at hz
  simpa only [mem_closedBall, dist_zero_right] using hz

/-- The unnormalised physical Perron lift, for all poles and all evaluation
points up to the boundary. -/
theorem regularLift_eq_reflected {a z : ℂ}
    (ha : a ∈ domain.region) (hz : z ∈ closure domain.region) :
    regularLift domain a z = 4 * DiskGreen.regularPart a z := by
  have hu : HarmonicContOnCl (DiskGreen.regularPart a) domain.region := by
    constructor
    · intro w hw
      exact DiskGreen.harmonic_regularPart (inside_norm ha) (inside_norm hw).le
    · intro w hw
      exact (DiskGreen.harmonic_regularPart (inside_norm ha) (closed_norm hw)).1.continuousAt.continuousWithinAt
  have htr : EqOn ((4 : ℝ) • DiskGreen.regularPart a) (regularData a) (frontier domain.region) := by
    intro w hw
    have H := DiskGreen.regularPart_eq a w
    rw [DiskGreen.kernel_boundary (norm_boundary hw) a] at H
    simp only [mul_zero, zero_add] at H
    simp only [Pi.smul_apply, smul_eq_mul, PDELibNextR25.PlanarGreenRobin.regularData_eq_log,
      H]
  exact PDELib.Elliptic.DomainPerron.envelope_eq domain.isOpen domain.compact
    (hu.const_smul (4 : ℝ)) htr hz

/-- Identification uses the same normalisation at the diagonal as off it. -/
theorem physical_kernel_eq {a z : ℂ} (ha : a ∈ domain.region) (hz : z ∈ closure domain.region) :
    PDELibNextR25.PlanarGreenRobin.kernel domain a z = DiskGreen.kernel a z := by
  unfold PDELibNextR25.PlanarGreenRobin.kernel PDELibNextR25.PlanarGreenRobin.fundamental
    PDELibNextR25.PlanarGreenRobin.regularPart DiskGreen.kernel
  rw [regularLift_eq_reflected ha hz]
  field_simp [Real.pi_ne_zero]
  ring

theorem disk_reciprocal : Reciprocal domain := by
  intro a ha z hz _
  rw [physical_kernel_eq ha (subset_closure hz), physical_kernel_eq hz (subset_closure ha)]
  exact DiskGreen.kernel_symmetric a z

theorem physical_robin_eq {a : ℂ} (ha : a ∈ domain.region) :
    PDELibNextR25.PlanarGreenRobin.robin domain a = DiskGreen.robin a := by
  unfold PDELibNextR25.PlanarGreenRobin.robin PDELibNextR25.PlanarGreenRobin.regularPart
    DiskGreen.robin
  rw [regularLift_eq_reflected ha (subset_closure ha)]
  field_simp [Real.pi_ne_zero]
  ring

/-- An actual stationary point of the Perron Robin function on the disk must
be the origin. The derivative is tested in its explicit gradient direction. -/
theorem eq_zero_of_robin_critical {a : ℂ} (ha : a ∈ domain.region)
    (hc : fderiv ℝ (PDELibNextR25.PlanarGreenRobin.robin domain) a = 0) : a = 0 := by
  let R := PDELibNextR25.PlanarGreenRobin.robin domain
  have hd : DifferentiableAt ℝ R a :=
    (((PDELibNextR25.PlanarGreenRobin.robin_contDiffOn_one domain) a ha).contDiffAt
      (domain.isOpen.mem_nhds ha)).differentiableAt (by norm_num)
  have hR : HasFDerivAt R (0 : ℂ →L[ℝ] ℝ) a := by
    simpa only [R, hc] using hd.hasFDerivAt
  have hEq : DiskGreen.robin =ᶠ[𝓝 a] R := by
    filter_upwards [domain.isOpen.mem_nhds ha] with z hz
    exact (physical_robin_eq hz).symm
  have hD : HasFDerivAt DiskGreen.robin (0 : ℂ →L[ℝ] ℝ) a := hR.congr_of_eventuallyEq hEq
  let g := PDELibNextR7.Reduction.DiskRobinTilt.gradient a
  have hline : HasDerivAt (fun t : ℝ => a + t • g) g 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add a
  have h1 : HasDerivAt (fun t : ℝ => DiskGreen.robin (a + t • g)) 0 0 := by
    simpa only [Function.comp_def, zero_apply] using hD.comp_hasDerivAt_of_eq 0 hline (by simp)
  have h2 := PDELibNextR7.Reduction.DiskRobinTilt.robin_directional (inside_norm ha) g
  have hgg : ⟪g,g⟫_ℝ = 0 := h2.unique h1
  have hg : g = 0 := inner_self_eq_zero.mp hgg
  change (1 / (Real.pi * (1 - ‖a‖ ^ 2)) : ℝ) • a = 0 at hg
  have hden : 0 < 1 - ‖a‖ ^ 2 := by
    nlinarith [inside_norm ha, norm_nonneg a,
      mul_pos (sub_pos.mpr (inside_norm ha)) (by positivity : 0 < 1 + ‖a‖)]
  exact (smul_eq_zero_iff_right (by positivity : (1 / (Real.pi * (1 - ‖a‖ ^ 2)) : ℝ) ≠ 0)).mp hg

end PDELibNextR59.DiskRobinSelection
