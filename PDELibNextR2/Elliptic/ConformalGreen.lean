module
public import PDELibNextR2.Elliptic.ConformalDirichlet
public import PDELibNextR2.Elliptic.DiskGreenBoundary
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The physical logarithmic pole and Robin function in conformal coordinates

For a conformal parametrization e of a planar domain, the radius correction
is the logarithm of the norm of the derivative of e at the original pole.
The Green function is evaluated in the image domain. This file uses the
kernel and boundary estimates of PDELib and Mathlib's slope characterization.
仅供个人科研。原始证明，基于 PDELib 圆盘 Green 核与 Mathlib 复分析。 -/
@[expose] public noncomputable section
open Complex Set Filter Metric InnerProductSpace
open scoped Topology
namespace PDELib.Elliptic.ConformalGreen
open ConformalDirichlet (domain)
local notation "D" => ball (0 : ℂ) 1
local notation "K" => closedBall (0 : ℂ) 1

/-- Dirichlet Green kernel in the physical chart image. -/
def kernel (e : OpenPartialHomeomorph ℂ ℂ) (a z : ℂ) : ℝ :=
  DiskGreen.kernel (e.symm a) (e.symm z)

theorem kernel_in_coordinates (e : OpenPartialHomeomorph ℂ ℂ) {w z : ℂ}
    (hw : w ∈ e.source) (hz : z ∈ e.source) :
    kernel e (e w) (e z) = DiskGreen.kernel w z := by
  simp only [kernel, e.left_inv hw, e.left_inv hz]

theorem kernel_boundary (e : OpenPartialHomeomorph ℂ ℂ) (hK : K ⊆ e.source)
    (a : ℂ) {z : ℂ} (hz : z ∈ frontier (domain e)) : kernel e a z = 0 := by
  rw [ConformalDirichlet.frontier_domain e hK] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  rw [kernel,e.left_inv (hK (sphere_subset_closedBall ht))]
  exact DiskGreen.kernel_boundary (by simpa [mem_sphere,dist_zero_right] using ht) _

theorem harmonic_off_pole (e : OpenPartialHomeomorph ℂ ℂ) (hK : K ⊆ e.source)
    (he : AnalyticOnNhd ℂ e.symm (domain e)) {a z : ℂ}
    (ha : a ∈ domain e) (hz : z ∈ domain e) (hza : z ≠ a) :
    HarmonicAt (kernel e a) z := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hz
  have hxs := hK (ball_subset_closedBall hx)
  have hys := hK (ball_subset_closedBall hy)
  apply ConformalDirichlet.harmonic_comp (a := (e.symm : ℂ → ℂ)) _ (he _ ⟨y,hy,rfl⟩)
  rw [e.left_inv hxs,e.left_inv hys]
  exact DiskGreen.harmonic_kernel (by simpa using hx) (by simpa using (ball_subset_closedBall hy))
    (fun h => hza (congrArg e h))

/-- The renormalized physical kernel has a finite diagonal value.
The sign convention is G(a,z) = -log|z-a|/(2π) - R(a) + o(1). -/
theorem diagonal_limit (e : OpenPartialHomeomorph ℂ ℂ) (hK : K ⊆ e.source)
    {a d : ℂ} (ha : a ∈ D) (he : HasDerivAt (e : ℂ → ℂ) d a) (hd : d ≠ 0) :
    Tendsto (fun z : ℂ => kernel e (e a) (e z) + Real.log ‖e z - e a‖ / (2*Real.pi))
      (𝓝[≠] a) (𝓝 (-(DiskGreen.robin a - Real.log ‖d‖ / (2*Real.pi)))) := by
  have has := hK (ball_subset_closedBall ha)
  have hlimit := (DiskGreen.tendsto_renormalized_kernel (by simpa using ha)).add
    ((Real.continuousAt_log (norm_ne_zero_iff.mpr hd)).tendsto.comp he.tendsto_slope.norm |>.div_const (2*Real.pi))
  rw [neg_sub,sub_eq_add_neg,add_comm]
  apply hlimit.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds has),
    self_mem_nhdsWithin] with z hzs hne
  have hz : z ≠ a := hne
  have hza : e z ≠ e a := fun eq => hz (e.injOn hzs has eq)
  rw [kernel_in_coordinates e has hzs]
  change DiskGreen.kernel a z + Real.log ‖z-a‖ / _ + Real.log ‖slope (e : ℂ → ℂ) a z‖ / _ = _
  rw [slope_def_field,norm_div,Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza))
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))]
  ring

end PDELib.Elliptic.ConformalGreen
