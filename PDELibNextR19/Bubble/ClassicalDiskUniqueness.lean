import PDELibNextR19.Bubble.ClassicKernelModes
import PDELibNextR19.Bubble.ClassicalFourierCompleteness
import PDELibNextR19.Bubble.ClassicalDiskGeometry
import PDELib.External.DifferentialGeometry.Analysis.InnerProductSpace.Laplacian

/-!
# Actual classical Dirichlet uniqueness for the bubble operator on a disk

Original private PDELib R19 proofs by OpenAI Codex, 2026. The physical PDE is
converted into its actual Fourier equations, the three types of channels are
closed by their proved uniqueness, and genuine Fourier completeness plus
continuity recovers every point including the centre. No modal equation,
representation, a priori bound, or inverse is assumed. Reuses the recorded
Mathlib and DifferentialGeometry calculus and Fourier authorship.

The precise class is globally real C² functions on the complex plane, restricted
to a round disk of radius δ exp(T), with δ>0 and T>0. This is not yet arbitrary
weak-solution uniqueness, an augmented inverse, or a general-domain estimate.
Private research use; no external publication or transmission.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR19.ClassicalDiskUniqueness
open PDELibNextR7.MovingProjection

/-- Vanishing of the physical homogeneous Dirichlet kernel on the closed disk. -/
theorem closedDisk_zero {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), u x=0)
    (hPDE : ∀x∈closedBall ξ (δ*Real.exp T), Laplacian.laplacian u x+
      Real.exp (wholeBubble (δ^2) ξ x)*u x=0) :
    ∀x∈closedBall ξ (δ*Real.exp T), u x=0 := by
  have H := ClassicKernelModes.closedBall_coefficients_zero hδ hT ξ hu htrace hPDE
  apply ClassicalDiskGeometry.vanish_on_disk hδ ξ hu.continuous.continuousAt
  intro t ht θ
  have C := ClassicalFourierCompleteness.circle_zero hδ ξ hu.continuous t
    (fun b n => H b n t ht) θ
  simpa only [PDELibNextR13.PolarDifferential.point_eq_circlePoint] using C

/-- A classical PDE on the open disk extends to its boundary by continuity. -/
theorem equation_closed_of_open {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hPDE : ∀x∈ball ξ (δ*Real.exp T), Laplacian.laplacian u x+
      Real.exp (wholeBubble (δ^2) ξ x)*u x=0) :
    ∀x∈closedBall ξ (δ*Real.exp T), Laplacian.laplacian u x+
      Real.exp (wholeBubble (δ^2) ξ x)*u x=0 := by
  have CL : Continuous (Laplacian.laplacian u) :=
    continuous_iff_continuousAt.mpr fun _ => hu.contDiffAt.continuousAt_laplacian
  have CV := (Real.continuous_exp.comp (wholeBubble_continuous (sq_pos_of_pos hδ) ξ)).mul hu.continuous
  have E : EqOn (fun x => Laplacian.laplacian u x+
      Real.exp (wholeBubble (δ^2) ξ x)*u x) (fun _ => 0) (ball ξ (δ*Real.exp T)) := hPDE
  have C := E.closure (CL.add CV) continuous_const
  rw [closure_ball ξ (show δ*Real.exp T≠0 by positivity)] at C
  exact C

/-- No extra value bound is assumed: compactness of the disk supplies it in
the Fourier proof. The original PDE is required only in the open disk. -/
theorem zero {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), u x=0)
    (hPDE : ∀x∈ball ξ (δ*Real.exp T), Laplacian.laplacian u x+
      Real.exp (wholeBubble (δ^2) ξ x)*u x=0) :
    ∀x∈closedBall ξ (δ*Real.exp T), u x=0 :=
  closedDisk_zero hδ hT ξ hu htrace (equation_closed_of_open hδ ξ hu hPDE)

/-- Actual classical solutions with the same source and boundary trace agree.
There is no modal uniqueness, source regularity or solution representation premise. -/
theorem same_source {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    {u v F : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), u x=v x)
    (huPDE : ∀x∈ball ξ (δ*Real.exp T), Laplacian.laplacian u x+
      Real.exp (wholeBubble (δ^2) ξ x)*u x=F x)
    (hvPDE : ∀x∈ball ξ (δ*Real.exp T), Laplacian.laplacian v x+
      Real.exp (wholeBubble (δ^2) ξ x)*v x=F x) :
    ∀x∈closedBall ξ (δ*Real.exp T), u x=v x := by
  have H := zero hδ hT ξ (hu.sub hv)
    (fun x hx => sub_eq_zero.mpr (htrace x hx)) (fun x hx => by
      change Laplacian.laplacian (u-v) x+
        Real.exp (wholeBubble (δ^2) ξ x)*(u x-v x)=0
      rw [hu.contDiffAt.laplacian_sub hv.contDiffAt]
      have A := huPDE x hx
      have B := hvPDE x hx
      linear_combination A-B)
  intro x hx
  exact sub_eq_zero.mp (H x hx)

end PDELibNextR19.ClassicalDiskUniqueness
