module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic.Linarith

/-! A posteriori validation of an approximate zero in a closed ball. -/
public section

open Set Metric
open scoped NNReal
namespace PDELib.Perturbation.Certificate

variable {E : Type*} [MetricSpace E] [CompleteSpace E]

/-- The defect at the centre and a local Lipschitz bound imply ball invariance,
existence, uniqueness, and an a posteriori error bound at every point of the ball. -/
theorem closedBall_fixedPoint (T : E → E) (a : E) {r : ℝ} {K : ℝ≥0}
    (hr : 0 ≤ r) (hK : K < 1)
    (hLip : LipschitzOnWith K T (closedBall a r))
    (hsize : dist (T a) a + (K : ℝ) * r ≤ r) :
    ∃ u ∈ closedBall a r, T u = u ∧
      (∀ v ∈ closedBall a r, T v = v → v = u) ∧
      ∀ v ∈ closedBall a r, dist v u ≤ dist v (T v) / (1 - (K : ℝ)) := by
  have ha := mem_closedBall_self (x := a) hr
  have hm : MapsTo T (closedBall a r) (closedBall a r) := by
    intro x hx
    calc dist (T x) a ≤ dist (T x) (T a) + dist (T a) a := dist_triangle _ _ _
      _ ≤ K * r + dist (T a) a := add_le_add_left
        ((hLip.dist_le_mul x hx a ha).trans
          (mul_le_mul_of_nonneg_left hx K.coe_nonneg)) _
      _ ≤ r := by linarith
  let S := hm.restrict T _ _
  have hc : ContractingWith K S := ⟨hK, LipschitzWith.of_dist_le_mul
    (fun x y => hLip.dist_le_mul _ x.2 _ y.2)⟩
  let : CompleteSpace (closedBall a r) := isClosed_closedBall.completeSpace_coe
  let : Nonempty (closedBall a r) := ⟨⟨a, ha⟩⟩
  let u := hc.fixedPoint S
  have hu := hc.fixedPoint_isFixedPt
  refine ⟨u, u.2, congrArg Subtype.val hu, ?_, ?_⟩
  · intro v hv he
    have hv' : Function.IsFixedPt S (⟨v, hv⟩ : closedBall a r) := Subtype.ext he
    exact congrArg Subtype.val (hc.fixedPoint_unique hv')
  · intro v hv
    exact hc.dist_le_of_fixedPoint (⟨v, hv⟩ : closedBall a r) hu

section Newton
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The derivative defect concerns the actual preconditioned map. Injectivity
of the preconditioner converts a fixed point into a zero of the original equation. -/
theorem approximate_zero (F : X → Y) (B : Y →L[ℝ] X) (hB : Function.Injective B)
    (D : X → X →L[ℝ] Y) (a : X) {r : ℝ} {K : ℝ≥0} (hr : 0 ≤ r) (hK : K < 1)
    (hD : ∀ x ∈ closedBall a r, HasFDerivWithinAt F (D x) (closedBall a r) x)
    (hdef : ∀ x ∈ closedBall a r, ‖ContinuousLinearMap.id ℝ X - B.comp (D x)‖ ≤ (K : ℝ))
    (hsize : ‖B (F a)‖ + (K : ℝ) * r ≤ r) :
    ∃ u ∈ closedBall a r, F u = 0 ∧
      (∀ v ∈ closedBall a r, F v = 0 → v = u) ∧
      ∀ v ∈ closedBall a r, dist v u ≤ ‖B (F v)‖ / (1 - (K : ℝ)) := by
  let T (x : X) := x - B (F x)
  have hd (x : X) (hx : x ∈ closedBall a r) :
      HasFDerivWithinAt T (ContinuousLinearMap.id ℝ X - B.comp (D x)) (closedBall a r) x :=
    (hasFDerivWithinAt_id _ _).sub (B.hasFDerivAt.comp_hasFDerivWithinAt x (hD x hx))
  have hl : LipschitzOnWith K T (closedBall a r) :=
    (convex_closedBall a r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hd (fun x hx => hdef x hx)
  have hdist (x : X) : dist x (T x) = ‖B (F x)‖ := by simp [T]
  obtain ⟨u, hu, he, huniq, herr⟩ := closedBall_fixedPoint T a hr hK hl
    (by rwa [dist_comm, hdist])
  have hiff (x : X) : T x = x ↔ F x = 0 := by
    change x - B (F x) = x ↔ F x = 0
    rw [sub_eq_self]
    exact ⟨fun h => hB (h.trans B.map_zero.symm), fun h => h ▸ B.map_zero⟩
  exact ⟨u, hu, (hiff u).mp he, fun v hv hz => huniq v hv ((hiff v).mpr hz),
    fun v hv => (herr v hv).trans_eq (by rw [hdist])⟩
end Newton
end PDELib.Perturbation.Certificate
