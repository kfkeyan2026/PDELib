module

public import PDELib.Perturbation.NewtonIteration
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! # A Newton certificate using an inverse only at the center

A Neumann series makes each Jacobian on the certification ball invertible.
The constants are conservative and independent of unknown zeros.

对局部导数、逆算子与初始残量施加定量控制，求得局部零点。
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

namespace PDELib.Perturbation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Stability of invertibility under a perturbation measured after applying
the center inverse. This version records the norm needed for Newton iteration. -/
theorem inverse_bound_of_half_defect [CompleteSpace X] (E : X ≃L[ℝ] Y) (A : X →L[ℝ] Y)
    (h : ‖ContinuousLinearMap.id ℝ X - (E.symm : Y →L[ℝ] X).comp A‖ ≤ 1 / 2) :
    A.IsInvertible ∧ ‖A.inverse‖ ≤ 2 * ‖(E.symm : Y →L[ℝ] X)‖ := by
  let T := (E.symm : Y →L[ℝ] X).comp A
  have ht : ‖(1 : X →L[ℝ] X) - T‖ < 1 := lt_of_le_of_lt h (by norm_num)
  have hu : IsUnit T := by simpa using isUnit_one_sub_of_norm_lt_one ht
  let J := (ContinuousLinearEquiv.ofUnit hu.unit).trans E
  have hJ (v : X) : J v = A v := by
    change E (hu.unit.val v) = A v
    rw [hu.unit_spec]
    simp [T]
  have hA : A.IsInvertible := ⟨J, ContinuousLinearMap.ext hJ⟩
  refine ⟨hA, ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_⟩
  intro v
  let w := A.inverse v
  have htw : T w = E.symm v := by
    change E.symm (A (A.inverse v)) = _
    rw [hA.self_apply_inverse]
  have he : ‖w - T w‖ ≤ (1 / 2) * ‖w‖ :=
    ((ContinuousLinearMap.id ℝ X - T).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hw : ‖w‖ ≤ ‖w - T w‖ + ‖T w‖ := by
    simpa only [sub_add_cancel] using norm_add_le (w - T w) (T w)
  rw [htw] at hw he
  have hd : ‖E.symm v‖ ≤ ‖(E.symm : Y →L[ℝ] X)‖ * ‖v‖ :=
    (E.symm : Y →L[ℝ] X).le_opNorm v
  change ‖w‖ ≤ _
  nlinarith only [hd, he, hw]

/-- Newton orbit using Mathlib's inverse of the supplied Jacobian. The theorem
below proves invertibility wherever the iteration evaluates that inverse. -/
def jacobianNewtonIterate (F : X → Y) (D : X → X →L[ℝ] Y) (a : X) : ℕ → X
  | 0 => a
  | n + 1 =>
    let x := jacobianNewtonIterate F D a n
    x - (D x).inverse (F x)

/-- A center-inverse-only semilocal Newton–Kantorovich certificate.
If the Jacobian is Lipschitz on the ball, the center derivative has inverse
norm `M`, `MLr ≤ 1/4`, and the first correction is at most `r/4`, the true
Newton orbit converges quadratically to the unique zero on this ball. -/
theorem newton_converges_of_center_inverse [CompleteSpace X]
    (F : X → Y) (D : X → X →L[ℝ] Y) (a : X) (E : X ≃L[ℝ] Y)
    (hDa : D a = (E : X →L[ℝ] Y)) {r L : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hD : ∀ x ∈ closedBall a r, HasFDerivWithinAt F (D x) (closedBall a r) x)
    (hlip : ∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r, ‖D x - D y‖ ≤ L * ‖x - y‖)
    (hsmall : ‖(E.symm : Y →L[ℝ] X)‖ * L * r ≤ 1 / 4)
    (hcenter : ‖E.symm (F a)‖ ≤ r / 4) :
    (∀ x ∈ closedBall a r, (D x).IsInvertible) ∧
    ∃ u ∈ closedBall a r, F u = 0 ∧
      (∀ v ∈ closedBall a r, F v = 0 → v = u) ∧
      (∀ n, jacobianNewtonIterate F D a n ∈ closedBall a r) ∧
      (∀ n, dist (jacobianNewtonIterate F D a (n + 1)) u ≤
        2 * ‖(E.symm : Y →L[ℝ] X)‖ * L * dist (jacobianNewtonIterate F D a n) u ^ 2) ∧
      Tendsto (jacobianNewtonIterate F D a) atTop (𝓝 u) := by
  classical
  let B : Y →L[ℝ] X := E.symm
  have ha := mem_closedBall_self (x := a) hr
  have hbound (x) (hx : x ∈ closedBall a r) :
      (D x).IsInvertible ∧ ‖(D x).inverse‖ ≤ 2 * ‖B‖ := by
    apply inverse_bound_of_half_defect E
    have hid : ContinuousLinearMap.id ℝ X - B.comp (D x) = B.comp (D a - D x) := by
      ext z
      simp [hDa, B]
    change ‖ContinuousLinearMap.id ℝ X - B.comp (D x)‖ ≤ 1 / 2
    rw [hid]
    have hx' : ‖a - x‖ ≤ r := by simpa [dist_eq_norm, norm_sub_rev a x] using hx
    calc
      _ ≤ ‖B‖ * ‖D a - D x‖ := B.opNorm_comp_le _
      _ ≤ ‖B‖ * (L * ‖a - x‖) := mul_le_mul_of_nonneg_left (hlip a ha x hx) (norm_nonneg _)
      _ ≤ ‖B‖ * L * r := by rw [← mul_assoc]; gcongr
      _ ≤ (1 / 4 : ℝ) := hsmall
      _ ≤ _ := by norm_num
  let J (x : X) : X ≃L[ℝ] Y :=
    if hx : x ∈ closedBall a r then Classical.choose (hbound x hx).1 else E
  have hJ (x) (hx : x ∈ closedBall a r) : (J x : X →L[ℝ] Y) = D x := by
    dsimp only [J]
    rw [dite_eq_left hx]
    exact Classical.choose_spec (hbound x hx).1
  have hI (x) (hx : x ∈ closedBall a r) : (D x).inverse = ((J x).symm : Y →L[ℝ] X) := by
    rw [← hJ x hx, ContinuousLinearMap.inverse_equiv]
  have hi0 : ((J a).symm : Y →L[ℝ] X) = B := by
    rw [← hI a ha, hDa, ContinuousLinearMap.inverse_equiv]
  obtain ⟨u, hu, hzero, huniq, horbit, hquad, hlim⟩ :=
    newton_quadratic_convergence F J a hr (by positivity : 0 ≤ 2 * ‖B‖) hL
      (fun x hx ↦ (hJ x hx).symm ▸ hD x hx)
      (fun x hx y hy ↦ by rw [hJ x hx, hJ y hy]; exact hlip x hx y hy)
      (fun x hx ↦ (hI x hx) ▸ (hbound x hx).2)
      (by change ‖B‖ * L * r ≤ 1 / 4 at hsmall; linarith)
      (by change ‖((J a).symm : Y →L[ℝ] X) (F a)‖ ≤ r / 4; rw [hi0]; exact hcenter)
  have heq : jacobianNewtonIterate F D a = newtonIterate F J a := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [jacobianNewtonIterate, newtonIterate, ih, hI _ (horbit n)]
      rfl
  rw [heq]
  exact ⟨fun x hx ↦ (hbound x hx).1, u, hu, hzero, huniq, horbit, hquad, hlim⟩

end PDELib.Perturbation
