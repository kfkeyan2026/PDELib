import PDELibNextR7.Bubble.ProjectionExamples
import PDELibNextR4.Elliptic.PerforatedDirichlet

/-!
# Actual regular disk covers of arbitrary compact planar sets

Original private PDELib R34 proofs by OpenAI Codex /compactness_recon_r34.
The disk domain is constructed from accepted explicit exterior-disk geometry;
its Perron regularity is a theorem, not an input. Consequently local PDE
compactness can be applied inside arbitrary exhausting open sets without
assuming those sets carry a regular-domain structure. Inherited PDELib,
Mathlib and DifferentialGeometry author credits are retained. Personal
research use only; no external publication or transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR34.CompactDomainCover
open PDELibNextR7.MovingProjection
open PDELib.Elliptic.DomainPerron

/-- Every actual positive-radius disk is a regular Perron domain. -/
def disk (c : ℂ) {r : ℝ} (hr : 0 < r) : Domain :=
  Domain.ofExteriorDisks (ball c r) isOpen_ball
    (by rw [closure_ball c hr.ne']; exact isCompact_closedBall _ _)
    (exteriorDiskCondition_ball c hr)

@[simp] theorem disk_region (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (disk c hr).region = ball c r := rfl

@[simp] theorem disk_closure (c : ℂ) {r : ℝ} (hr : 0 < r) :
    closure (disk c hr).region = closedBall c r := closure_ball c hr.ne'

/-- An arbitrary compact set is strictly inside an actual regular disk. -/
theorem exists_disk_containing {K : Set ℂ} (hK : IsCompact K) :
    ∃ (r : ℝ) (hr : 0 < r), K ⊆ (disk 0 hr).region := by
  obtain ⟨R,hR,hbound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨R+1,by positivity,?_⟩
  intro x hx
  change dist x 0 < R+1
  rw [dist_zero_right]
  exact lt_of_le_of_lt (hbound x hx) (by linarith)

/-- The regular domain needed by the local PDE compactness proof is derived
from compactness of the test region, with no geometric premise on ambient
members of an exhausting family. -/
theorem exists_domain_containing {K : Set ℂ} (hK : IsCompact K) :
    ∃ D : Domain, K ⊆ D.region := by
  obtain ⟨r,hr,hs⟩ := exists_disk_containing hK
  exact ⟨disk 0 hr,hs⟩

end PDELibNextR34.CompactDomainCover
