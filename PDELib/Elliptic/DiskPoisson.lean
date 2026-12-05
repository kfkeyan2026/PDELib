module

public import PDELib.Elliptic.DiskDirichlet
public import PDELib.External.DifferentialGeometry.Analysis.Integration.Convolution.Laplacian
public import PDELib.External.DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.Distribution

/-! # Classical inhomogeneous Dirichlet problem on the unit disk

Convolving the planar fundamental solution with the source gives a particular
solution. A Poisson extension corrects its trace. We allow any compactly
supported `C²` source on the entire plane and arbitrary continuous circle data.
The convolution argument follows qinz1yang/differential-geometry,
`Disk/RegularizerLaplacian.lean`, at the pinned Apache-2.0 revision in
`inventory/sources.tsv`. -/

@[expose] public noncomputable section
open MeasureTheory InnerProductSpace Metric Set
open scoped Topology Convolution
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELib.Elliptic.DiskPoisson

local notation "D" => ball (0 : ℂ) 1
local notation "K" => closedBall (0 : ℂ) 1
local notation "S" => sphere (0 : ℂ) 1

/-- A normalized whole-plane logarithmic particular solution. -/
def potential (f : ℂ → ℝ) : ℂ → ℝ :=
  (-(2 * Real.pi)⁻¹) • ((fun z : ℂ => Real.log ‖z‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] f)

theorem contDiff_potential {f : ℂ → ℝ} (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (potential f) := by
  unfold potential
  exact (hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    locallyIntegrable_log_norm_complex hf).const_smul (-(2 * Real.pi)⁻¹)

theorem laplacian_potential {f : ℂ → ℝ} (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f) (z : ℂ) :
    Laplacian.laplacian (potential f) z = -f z := by
  have hd := hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    locallyIntegrable_log_norm_complex hf
  have he := integral_log_norm_mul_laplacian
    (show HasCompactSupport (fun w : ℂ => f (z-w)) from hc.comp_homeomorph (Homeomorph.subLeft z))
    (hf.comp (contDiff_const.sub contDiff_id))
  simp only [laplacian_comp_const_sub, sub_zero] at he
  rw [potential, laplacian_smul _ hd.contDiffAt,
    MeasureTheory.laplacian_convolution_right _ locallyIntegrable_log_norm_complex hc hf z]
  change -(2 * Real.pi)⁻¹ * (∫ w : ℂ, Real.log ‖w‖ * Laplacian.laplacian f (z-w)) = -f z
  rw [he]
  field_simp

/-- Boundary correction of the logarithmic potential. -/
def solution (f g : ℂ → ℝ) : ℂ → ℝ := potential f + DiskDirichlet.solution (g - potential f)

/-- Pointwise interior equation, continuous attainment of the prescribed boundary
values and uniqueness among classical solutions continuous on the closed disk. -/
theorem solve {f g : ℂ → ℝ} (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f)
    (hg : ContinuousOn g S) :
    ContinuousOn (solution f g) K ∧ (∀ z ∈ D, ContDiffAt ℝ 2 (solution f g) z ∧
      Laplacian.laplacian (solution f g) z = -f z) ∧ EqOn (solution f g) g S ∧
    ∀ v : ℂ → ℝ, ContinuousOn v K → (∀ z ∈ D, ContDiffAt ℝ 2 v z ∧
      Laplacian.laplacian v z = -f z) → EqOn v g S → EqOn v (solution f g) K := by
  let p := potential f
  let b := g - p
  have hp : ContDiff ℝ 2 p := contDiff_potential hc hf
  have hb := DiskDirichlet.classical_solution (g := b) (hg.sub hp.continuous.continuousOn)
  have hcont : ContinuousOn (DiskDirichlet.solution b) K := by
    simpa only [closure_ball _ one_ne_zero] using hb.continuousOn
  refine ⟨hp.continuous.continuousOn.add hcont, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨hp.contDiffAt.add (hb.1 z hz).1, by
      rw [solution, hp.contDiffAt.laplacian_add (hb.1 z hz).1,
        (hb.1 z hz).2.self_of_nhds, Pi.zero_apply, add_zero, laplacian_potential hc hf]⟩
  · intro z hz
    change p z + DiskDirichlet.solution b z = g z
    rw [DiskDirichlet.solution_boundary b hz]
    change p z + (g z - p z) = g z
    ring
  · intro v hvc hvi hvb
    have hH : HarmonicContOnCl (v-p) D := by
      refine ⟨fun z hz => ⟨(hvi z hz).1.sub hp.contDiffAt, ?_⟩, ?_⟩
      · filter_upwards [isOpen_ball.mem_nhds hz] with y hy
        rw [(hvi y hy).1.laplacian_sub hp.contDiffAt, (hvi y hy).2, laplacian_potential hc hf]
        simp
      · simpa only [closure_ball _ one_ne_zero] using hvc.sub hp.continuous.continuousOn
    have he := DiskDirichlet.eqOn_solution (g := b) (v := v-p) hH
      (fun x hx => by change v x - p x = g x - p x; rw [hvb hx])
    intro x hx
    have hx' := he hx
    change v x - p x = DiskDirichlet.solution b x at hx'
    change v x = p x + DiskDirichlet.solution b x
    linarith

end PDELib.Elliptic.DiskPoisson
