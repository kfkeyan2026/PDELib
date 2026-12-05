import PDELibNextR19.Bubble.ClassicalFourierCalculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Actual local extensions for the physical Fourier coefficient

Original private PDELib R20 proofs by OpenAI Codex, 2026. Mathlib supplies
smooth bump functions; their product with the actual local C² function is
proved globally C², and equals the original on a smaller physical ball.
The extension is derived rather than assumed. Inherited PDELib and Mathlib
authorship is retained. Private research use; no publication or transmission.
-/
noncomputable section
open Real Set Metric Filter Topology
namespace PDELibNextR20.LocalFourierExtension
open PDELibNextR13.PolarDifferential
open PDELibNextR19 ClassicalFourier ClassicalFourierCalculus

/-- A local C² function has an actual C² extension agreeing on any smaller ball. -/
theorem exists_extension {ξ : ℂ} {r R : ℝ} (hr : 0<r) (hrR : r<R)
    {u : ℂ → ℝ} (hu : ContDiffOn ℝ 2 u (ball ξ R)) :
    ∃g : ℂ → ℝ, ContDiff ℝ 2 g ∧ EqOn g u (ball ξ r) := by
  let χ : ContDiffBump ξ :=
    { rIn := r
      rOut := (r+R)/2
      rIn_pos := hr
      rIn_lt_rOut := by linarith }
  let g : ℂ → ℝ := fun x => χ x*u x
  have HC : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x∈tsupport χ
    · have HX : x∈ball ξ R := by
        rw [χ.tsupport_eq,mem_closedBall] at hx
        simp only [χ] at hx
        exact (mem_ball.mpr (by linarith))
      exact χ.contDiff.contDiffAt.mul (hu.contDiffAt (isOpen_ball.mem_nhds HX))
    · have H : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
        simp only [g,image_eq_zero_of_notMem_tsupport hy,zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq H
  refine ⟨g,HC,fun x hx => ?_⟩
  have H : χ x=1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx)
  simp only [g,H,one_mul]

/-- Actual physical circle points are strictly inside the original disk. -/
theorem point_mem_ball {δ T t : ℝ} (hδ : 0<δ) (ξ : ℂ) (ht : t<T) (θ : ℝ) :
    point δ ξ t θ∈ball ξ (δ*Real.exp T) := by
  rw [point_eq_circlePoint,mem_ball,dist_eq_norm,
    PDELibNextR8.FourierSource.circle_distance hδ]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ht) hδ

/-- Equality of physical functions on a ball gives equality of the actual
coefficient near every strictly interior logarithmic radius. -/
theorem coefficient_eventuallyEq {δ r t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {u v : ℂ → ℝ} (heq : EqOn u v (ball ξ r)) (ht : δ*Real.exp t<r)
    (b : Bool) (n : ℕ) :
    coefficient δ ξ u b n =ᶠ[𝓝 t] coefficient δ ξ v b n := by
  have H : ∀ᶠs in 𝓝 t, δ*Real.exp s<r :=
    (isOpen_lt (continuous_const.mul Real.continuous_exp) continuous_const).mem_nhds ht
  filter_upwards [H] with s hs
  unfold coefficient average pullback
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [heq]
  rw [point_eq_circlePoint,mem_ball,dist_eq_norm,
    PDELibNextR8.FourierSource.circle_distance hδ]
  exact hs

/-- A proved physical equality on an open ball supplies the full local germ. -/
theorem germ_of_eqOn_ball {ξ x : ℂ} {r : ℝ} {u v : ℂ → ℝ}
    (heq : EqOn u v (ball ξ r)) (hx : x∈ball ξ r) : u =ᶠ[𝓝 x] v :=
  Filter.Eventually.mono (isOpen_ball.mem_nhds hx) (fun _ hy => heq hy)

end PDELibNextR20.LocalFourierExtension
