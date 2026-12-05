import PDELibNextR59.Benchmark.CubicDilation

open MeasureTheory Set
open scoped Pointwise
open PDELib.FunctionSpaces.Sobolev PDELibNextR59.CubicDilation

set_option maxHeartbeats 1500000

namespace PDELibNextR59.Checks.CubicDilation

/-- A nonzero cubic state on the unit ball gives the explicit scaled weak state
on the doubled ball, whose positive fourth moment is precisely half the original. -/
theorem doubled_ball :
    let Ω := Metric.ball (0 : Space) 1
    ∃ u : H10 (Metric.isOpen_ball : IsOpen Ω),
      let f : Space → ℝ := H10.toL2 Metric.isOpen_ball u
      let g : Fin 3 → Space → ℝ := fun i => H1.partialL2 i u.val
      0 < mass Ω f ∧
      Weak ((2:ℝ) • Ω) (rescale 2 (2:ℝ)⁻¹ f)
        (fun i => rescale 2 ((2:ℝ)⁻¹^2) (g i)) ∧
      gradEnergy ((2:ℝ) • Ω) (fun i => rescale 2 ((2:ℝ)⁻¹^2) (g i)) =
        (1/2)*mass Ω f ∧
      0 < mass ((2:ℝ) • Ω) (rescale 2 (2:ℝ)⁻¹ f) := by
  dsimp only
  obtain ⟨u,_,hm,_,h⟩ := exists_dilated_solution
    (Metric.isOpen_ball : IsOpen (Metric.ball (0:Space) 1))
    Metric.isBounded_ball (Metric.nonempty_ball.mpr (by norm_num))
  obtain ⟨_,hw,hbal,hs⟩ := h 2 (by norm_num)
  refine ⟨u,hm,hw,?_,?_⟩
  · simpa only [one_div] using hbal.trans hs
  · rw [hs]
    exact mul_pos (by norm_num) hm

#print axioms doubled_ball
end PDELibNextR59.Checks.CubicDilation
