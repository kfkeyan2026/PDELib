import PDELibNextR59.Benchmark.CubicZeroTraceDilation

open MeasureTheory Set
open scoped Pointwise
open PDELib.FunctionSpaces.Sobolev PDELibNextR59.CubicDilation
open PDELibNextR59.CubicZeroTraceDilation

namespace PDELibNextR59.Checks.CubicZeroTraceDilation
set_option maxHeartbeats 1800000

/-- Both states obey the actual Dirichlet trace condition. The doubled-domain state
has positive mass, exactly half the original, and satisfies every energy-space test. -/
theorem doubled_ball_all_energy_tests :
    let Ω := Metric.ball (0:Space) 1
    let hΩ : IsOpen Ω := Metric.isOpen_ball
    let hR : IsOpen ((2:ℝ) • Ω) := hΩ.smul₀ (by norm_num)
    ∃ (u : H10 hΩ) (v : H10 hR),
      let f := H10.toL2 hR v
      (f : Space → ℝ) =ᵐ[volume.restrict ((2:ℝ) • Ω)] rescale 2 (1/2) (H10.toL2 hΩ u) ∧
      0 < mass ((2:ℝ) • Ω) f ∧
      mass ((2:ℝ) • Ω) f = (1/2)*mass Ω (H10.toL2 hΩ u) ∧
      ∀ w : H10 hR, (∑ i : Fin 3, ∫ x in (2:ℝ) • Ω,
        H1.partialL2 i v.val x * H1.partialL2 i w.val x) =
        ∫ x in (2:ℝ) • Ω, (f x)^3*H10.toL2 hR w x := by
  dsimp only
  obtain ⟨u,hm,hu⟩ := exists_dilated_zeroTrace_solution
    (Metric.isOpen_ball : IsOpen (Metric.ball (0:Space) 1))
    Metric.isBounded_ball (Metric.nonempty_ball.mpr (by norm_num))
  obtain ⟨v,hv,_,_,_,hall,hscaled⟩ := hu 2 (by norm_num)
  refine ⟨u,v,?_,?_,?_,hall⟩
  · simpa only [one_div] using hv
  · rw [hscaled]
    exact mul_pos (by norm_num) hm
  · simpa only [one_div] using hscaled

#print axioms doubled_ball_all_energy_tests
end PDELibNextR59.Checks.CubicZeroTraceDilation
