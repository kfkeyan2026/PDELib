module

public import PDELib.Perturbation.ResidualCertificate
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Quadratic convergence of Newton iteration on a certified ball

The derivative is a varying linear equivalence. A Lipschitz bound on it and
a uniform bound on its inverses give a computable smallness criterion. The
quadratic remainder is derived on each line segment from the mean value theorem.

在球心导数可逆和定量小量条件下验证逐步更新导数的 Newton 迭代。
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology NNReal

namespace PDELib.Perturbation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Taylor's first-order remainder on a convex set with Lipschitz derivative.
The constant here is `L`, as obtained directly from the mean value inequality. -/
theorem quadratic_taylor_remainder (F : X → Y) (D : X → X →L[ℝ] Y)
    {s : Set X} (hs : Convex ℝ s) {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ x ∈ s, HasFDerivWithinAt F (D x) s x)
    (hlip : ∀ x ∈ s, ∀ y ∈ s, ‖D x - D y‖ ≤ L * ‖x - y‖)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    ‖F y - F x - D x (y - x)‖ ≤ L * ‖y - x‖ ^ 2 := by
  have hseg := hs.segment_subset hx hy
  calc
    _ ≤ (L * ‖y - x‖) * ‖y - x‖ :=
      (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z hz ↦ (hD z (hseg hz)).mono hseg)
        (fun z hz ↦ (hlip z (hseg hz) x hx).trans
          (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hL))
        (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    _ = _ := by ring

/-- Each step uses the inverse Jacobian at the current iterate. -/
def newtonIterate (F : X → Y) (D : X → X ≃L[ℝ] Y) (a : X) : ℕ → X
  | 0 => a
  | n + 1 =>
    let x := newtonIterate F D a n
    x - (D x).symm (F x)

/-- A semilocal Newton theorem with uniform inverse control. The center defect
is the norm of the first Newton correction. The theorem constructs the zero,
proves uniqueness on the ball, and gives a quadratic error bound at every step. -/
theorem newton_quadratic_convergence [CompleteSpace X]
    (F : X → Y) (D : X → X ≃L[ℝ] Y) (a : X) {r M L : ℝ}
    (hr : 0 ≤ r) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hD : ∀ x ∈ closedBall a r, HasFDerivWithinAt F (D x : X →L[ℝ] Y) (closedBall a r) x)
    (hlip : ∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r,
      ‖(D x : X →L[ℝ] Y) - (D y : X →L[ℝ] Y)‖ ≤ L * ‖x - y‖)
    (hinv : ∀ x ∈ closedBall a r, ‖((D x).symm : Y →L[ℝ] X)‖ ≤ M)
    (hsmall : M * L * r ≤ 1 / 2) (hcenter : ‖(D a).symm (F a)‖ ≤ r / 4) :
    ∃ u ∈ closedBall a r, F u = 0 ∧
      (∀ v ∈ closedBall a r, F v = 0 → v = u) ∧
      (∀ n, newtonIterate F D a n ∈ closedBall a r) ∧
      (∀ n, dist (newtonIterate F D a (n + 1)) u ≤
        (M * L) * dist (newtonIterate F D a n) u ^ 2) ∧
      Tendsto (newtonIterate F D a) atTop (𝓝 u) := by
  let B : Y →L[ℝ] X := (D a).symm
  have ha := mem_closedBall_self (x := a) hr
  have hdef (x) (hx : x ∈ closedBall a r) :
      ‖ContinuousLinearMap.id ℝ X - B.comp (D x : X →L[ℝ] Y)‖ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    have hid : ContinuousLinearMap.id ℝ X - B.comp (D x : X →L[ℝ] Y) =
        B.comp ((D a : X →L[ℝ] Y) - (D x : X →L[ℝ] Y)) := by
      ext z
      simp [B]
    have hxa : ‖a - x‖ ≤ r := by simpa [dist_eq_norm, norm_sub_rev a x] using hx
    rw [hid]
    calc
      _ ≤ ‖B‖ * ‖(D a : X →L[ℝ] Y) - (D x : X →L[ℝ] Y)‖ := B.opNorm_comp_le _
      _ ≤ M * (L * ‖a - x‖) := mul_le_mul (hinv a ha) (hlip a ha x hx) (norm_nonneg _) hM
      _ ≤ M * L * r := by rw [← mul_assoc]; gcongr
      _ ≤ _ := by simpa using hsmall
  obtain ⟨u, hu, hzero, huniq, herr⟩ := Certificate.approximate_zero F B (D a).symm.injective
    (fun x ↦ (D x : X →L[ℝ] Y)) a hr (K := (1 / 2 : ℝ≥0)) (by norm_num) hD hdef
    (by change ‖(D a).symm (F a)‖ + _ ≤ r; norm_num; linarith)
  have hau : dist a u ≤ r / 2 := by
    have hc := herr a ha
    change dist a u ≤ ‖(D a).symm (F a)‖ / _ at hc
    norm_num at hc
    linarith
  have hstep (x) (hx : x ∈ closedBall a r) :
      dist (x - (D x).symm (F x)) u ≤ M * L * dist x u ^ 2 := by
    have hrem := quadratic_taylor_remainder F (fun z ↦ (D z : X →L[ℝ] Y))
      (convex_closedBall a r) hL hD hlip hx hu
    let e := F u - F x - D x (u - x)
    have hid : x - (D x).symm (F x) - u = (D x).symm e := by
      simp [e, hzero]
      abel
    rw [dist_eq_norm, hid]
    calc
      _ ≤ ‖((D x).symm : Y →L[ℝ] X)‖ * ‖e‖ := ((D x).symm : Y →L[ℝ] X).le_opNorm _
      _ ≤ M * (L * ‖u - x‖ ^ 2) := mul_le_mul (hinv x hx) hrem (norm_nonneg _) hM
      _ = _ := by rw [dist_eq_norm, norm_sub_rev u x]; ring
  let Xn := newtonIterate F D a
  have hnear (x) (hx : dist x u ≤ r / 2) : x ∈ closedBall a r := by
    change dist x a ≤ r
    have ht := dist_triangle x u a
    rw [dist_comm u a] at ht
    linarith
  have hlinear (x) (hx : dist x u ≤ r / 2) :
      dist (x - (D x).symm (F x)) u ≤ (1 / 2) * dist x u := by
    refine (hstep x (hnear x hx)).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (show dist x u ≤ r by linarith) (mul_nonneg hM hL)).trans hsmall) dist_nonneg
  have hclose (n) : dist (Xn n) u ≤ r / 2 := by
    induction n with
    | zero => exact hau
    | succ n ih =>
      exact (hlinear _ ih).trans (by linarith [dist_nonneg (x := Xn n) (y := u)])
  refine ⟨u, hu, hzero, huniq, fun n ↦ hnear _ (hclose n), fun n ↦ hstep _ (hnear _ (hclose n)), ?_⟩
  have hgeom (n : ℕ) : dist (Xn n) u ≤ (1 / 2 : ℝ) ^ n * dist a u := by
    induction n with
    | zero => simp [Xn, newtonIterate]
    | succ n ih =>
      refine (hlinear _ (hclose n)).trans ?_
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ dist_nonneg) hgeom
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_const (dist a u)

end PDELib.Perturbation
