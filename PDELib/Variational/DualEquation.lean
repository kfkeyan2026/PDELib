module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import PDELib.Perturbation.ResidualCertificate
public import Mathlib.Tactic.Positivity

/-! Semilinear equations with loads in the continuous dual of the energy space. -/
@[expose] public section
noncomputable section

open Metric
open scoped NNReal
namespace PDELib.Variational.DualEquation
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Assemble the solution operator from coercivity and Riesz representation. -/
def solve {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a) (f : StrongDual ℝ V) : V :=
  ha.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ V).symm f)

theorem solves {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a) (f : StrongDual ℝ V) (v : V) :
    a (solve ha f) v = f v := by
  rw [← ha.continuousLinearEquivOfBilin_apply, solve, ContinuousLinearEquiv.apply_symm_apply,
    InnerProductSpace.toDual_symm_apply]

omit [CompleteSpace V] in
theorem norm_bound {a : V →L[ℝ] V →L[ℝ] ℝ} {c : ℝ} 
    (h : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) {u : V} {f : StrongDual ℝ V}
    (hu : ∀ v, a u v = f v) : c * ‖u‖ ≤ ‖f‖ := by
  by_cases hzero : u = 0
  · simp [hzero]
  · apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hzero)).mp
    calc c * ‖u‖ * ‖u‖ ≤ a u u := h u
      _ = f u := hu u
      _ ≤ ‖f u‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖u‖ := f.le_opNorm _

/-- A nonlinear dual load with local Lipschitz constant Kc gives a unique
weak solution in the energy ball, with residual-to-solution error bounds. -/
theorem exists_unique_in_ball (a : V →L[ℝ] V →L[ℝ] ℝ) {c r : ℝ}
    (hc : 0 < c) (h : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (f : V → StrongDual ℝ V)
    (hr : 0 ≤ r) {K : ℝ≥0} (hK : K < 1)
    (hLip : ∀ x ∈ closedBall 0 r, ∀ y ∈ closedBall 0 r,
      ‖f x - f y‖ ≤ (K : ℝ) * c * dist x y)
    (hsmall : ‖f 0‖ + c * ((K : ℝ) * r) ≤ c * r) :
    ∃ u ∈ closedBall 0 r, (∀ v, a u v = f u v) ∧
      (∀ z ∈ closedBall 0 r, (∀ v, a z v = f z v) → z = u) ∧
      ∀ z ∈ closedBall 0 r, dist z u ≤ (‖a z - f z‖ / c) / (1 - (K : ℝ)) := by
  let ha : IsCoercive a := ⟨c, hc, h⟩
  let T (x : V) := solve ha (f x)
  have dist_bound (x y : V) (g : StrongDual ℝ V) (hg : ∀ v, a (x-y) v = g v) :
      dist x y ≤ ‖g‖ / c := by
    rw [dist_eq_norm, le_div_iff₀ hc, mul_comm]
    exact norm_bound h hg
  have dl (x y : V) : dist (T x) (T y) ≤ ‖f x - f y‖ / c := by
    apply dist_bound
    intro v
    simp [T, solves]
  have hl : LipschitzOnWith K T (closedBall 0 r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    apply (dl x y).trans
    apply (div_le_iff₀ hc).mpr
    simpa only [mul_right_comm] using hLip x hx y hy
  have hs : dist (T 0) 0 + (K : ℝ) * r ≤ r := by
    rw [dist_zero_right]
    have hb := norm_bound h (solves ha (f 0))
    change c * ‖T 0‖ ≤ ‖f 0‖ at hb
    nlinarith
  obtain ⟨u, hu, hfix, huniq, herr⟩ := Perturbation.Certificate.closedBall_fixedPoint
    T (0 : V) hr hK hl hs
  have residual (z : V) : dist z (T z) ≤ ‖a z - f z‖ / c := by
    apply dist_bound
    intro v
    simp [T, solves]
  refine ⟨u, hu, fun v => ?_, ?_, ?_⟩
  · calc a u v = a (T u) v := by rw [hfix]
         _ = f u v := solves ha (f u) v
  · intro z hz hw
    apply huniq z hz
    apply Eq.symm
    apply dist_le_zero.mp
    have eq : a z = f z := ContinuousLinearMap.ext hw
    simpa [eq] using residual z
  · intro z hz
    exact (herr z hz).trans (div_le_div_of_nonneg_right (residual z)
      (sub_pos.mpr (show (K : ℝ) < 1 from hK)).le)
end PDELib.Variational.DualEquation
