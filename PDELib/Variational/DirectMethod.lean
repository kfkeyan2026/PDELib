module

public import PDELib.Analysis.WeakCompactness
public import Mathlib.Topology.Semicontinuity.Basic

/-! 直接法在实 Hilbert 空间上的应用，使用 Riesz 对应和弱紧闭球。 -/
public section
open Set InnerProductSpace Metric
namespace PDELib.Variational.DirectMethod

/-- A weakly lower semicontinuous energy with a bounded nonempty sublevel
attains its global infimum. Only the sublevel at the supplied trial point matters. -/
theorem exists_minimizer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (J : H → ℝ) (a : H) (R : ℝ)
    (hbound : ∀ x, J x ≤ J a → ‖x‖ ≤ R)
    (hlsc : LowerSemicontinuous (fun l : WeakDual ℝ H =>
      J ((toDual ℝ H).symm l.toStrongDual))) :
    ∃ u, ‖u‖ ≤ R ∧ ∀ x, J u ≤ J x := by
  let K := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) R
  let e (x : H) := StrongDual.toWeakDual (toDual ℝ H x)
  have hK (x : H) (hx : ‖x‖ ≤ R) : e x ∈ K := by
    change toDual ℝ H x ∈ closedBall 0 R
    simpa using hx
  obtain ⟨l,hl,hmin⟩ := (hlsc.lowerSemicontinuousOn K).exists_isMinOn
    ⟨e a,hK a (hbound a le_rfl)⟩ (WeakDual.isCompact_closedBall 0 R)
  let u := (toDual ℝ H).symm l.toStrongDual
  have hu (x : H) (hx : ‖x‖ ≤ R) : J u ≤ J x := by
    have he := hmin (hK x hx)
    simpa [e,u] using he
  refine ⟨u,?_, fun x => ?_⟩
  · change l.toStrongDual ∈ closedBall 0 R at hl
    simpa [u] using hl
  · by_cases hx : J x ≤ J a
    · exact hu x (hbound x hx)
    · exact (hu a (hbound a le_rfl)).trans (le_of_not_ge hx)
end PDELib.Variational.DirectMethod
