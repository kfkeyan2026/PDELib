import PDELibNextR34.Bubble.CompactDomainCover
import PDELibNextR7.Bubble.ProjectionResidual

/-!
# The actual Perron projection on the unit disk

Original private PDELib R58 proofs by OpenAI Codex /projection_r58.
This file identifies the previously constructed domain Perron projection with
the accepted explicit radial Gelfand profile. The constant harmonic lifts are
proved from the actual Perron envelope, not assumed from radial symmetry.
The final equation uses the coordinate-independent Laplacian of the existing
general-domain projection. Existing PDELib, Mathlib and DifferentialGeometry
author credits are retained. Personal research use only; no external release.
-/
noncomputable section
open Set Metric InnerProductSpace
namespace PDELibNextR58.DiskProjection
open PDELibNextR7.MovingProjection
open PDELib.Elliptic DomainPerron

/-- The actual regular unit disk, with its already constructed Perron barriers. -/
def domain : Domain := PDELibNextR34.CompactDomainCover.disk (0 : ℂ) (r := 1) (by norm_num)

@[simp] theorem domain_region : domain.region = ball (0 : ℂ) 1 := rfl

@[simp] theorem domain_closure : closure domain.region = closedBall (0 : ℂ) 1 :=
  PDELibNextR34.CompactDomainCover.disk_closure _ _

theorem zero_mem : (0 : ℂ) ∈ domain.region := by
  simp

theorem zero_mem_closure : (0 : ℂ) ∈ closure domain.region := subset_closure zero_mem

theorem norm_boundary {z : ℂ} (hz : z ∈ frontier domain.region) : ‖z‖ = 1 := by
  rw [domain_region, frontier_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] at hz
  simpa only [mem_sphere, dist_zero_right] using hz

theorem sqDist_boundary {z : ℂ} (hz : z ∈ frontier domain.region) : sqDist 0 z = 1 := by
  simp [sqDist, norm_boundary hz]

theorem separated : Separated domain 1 0 := by
  intro z hz
  simp [norm_boundary hz]

/-- Equality is asserted on the closed disk; no extension outside is claimed. -/
theorem regularLift_eq_zero {z : ℂ} (hz : z ∈ closure domain.region) :
    regularLift domain 0 z = 0 := by
  have h := envelope_eq domain.isOpen domain.compact
    (u := fun _ : ℂ => (0 : ℝ)) (g := regularData 0) harmonicContOnCl_const
    (fun w hw => by simp [regularData, sqDist_boundary hw])
  exact h hz

/-- The actual harmonic error is the constant prescribed on the unit circle. -/
theorem error_eq (a : ℝ) {z : ℂ} (hz : z ∈ closure domain.region) :
    error domain a 0 z = 2 * Real.log (1 + a) := by
  have h := envelope_eq domain.isOpen domain.compact
    (u := fun _ : ℂ => 2 * Real.log (1 + a)) (g := defectData a 0)
    harmonicContOnCl_const (fun w hw => by simp [defectData, sqDist_boundary hw])
  exact h hz

/-- Identity with the existing explicit radial profile, for the actual lift. -/
theorem projected_eq (a : ℝ) {z : ℂ} (hz : z ∈ closure domain.region) :
    projected domain a 0 z = PDELibBubble.Disk.profile a z.re z.im := by
  rw [projected, regularLift_eq_zero hz, error_eq a hz]
  simp only [core, sqDist_cartesian, Complex.zero_re, Complex.zero_im, sub_zero,
    PDELibBubble.Disk.profile, PDELibBubble.Disk.radiusSq]
  ring

theorem matchingLoad_eq (a : ℝ) : matchingLoad domain a 0 = 8 * a := by
  simp [matchingLoad, regularLift_eq_zero zero_mem_closure]

/-- Exact nonlinear source for the corrected load, in the physical coordinates. -/
theorem source_eq {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ closure domain.region) :
    PDELibBubble.Disk.load a * Real.exp (projected domain a 0 z) =
      8 * a / (a + sqDist 0 z)^2 := by
  rw [projected_eq a hz, PDELibBubble.Disk.density ha]
  have hne : 1 + a ≠ 0 := by positivity
  simp only [PDELibBubble.Disk.load, PDELibBubble.Disk.radiusSq, sqDist_cartesian,
    Complex.zero_re, Complex.zero_im, sub_zero]
  field_simp

/-- The actual projected function solves the original unaugmented Gelfand PDE. -/
theorem projected_gelfand {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ domain.region) :
    -Laplacian.laplacian (projected domain a 0) z =
      PDELibBubble.Disk.load a * Real.exp (projected domain a 0 z) := by
  rw [source_eq ha (subset_closure hz)]
  exact projected_equation ha (by norm_num) separated hz

theorem projected_trace {a : ℝ} (ha : 0 ≤ a) {z : ℂ}
    (hz : z ∈ frontier domain.region) : projected domain a 0 z = 0 :=
  projected_boundary ha (by norm_num) separated z hz

theorem projected_regularity {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ domain.region) : ContDiffAt ℝ 2 (projected domain a 0) z :=
  projected_smooth ha (by norm_num) separated hz

end PDELibNextR58.DiskProjection
