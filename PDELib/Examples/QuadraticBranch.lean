module

public import PDELib.Perturbation.ResidualCertificate
public import Mathlib.Tactic

/-! A validated nonlinear perturbation, with explicit parameter interval and error constant. -/
public section
open Metric
open scoped NNReal
namespace PDELib.Examples.QuadraticBranch

/-- For |ε| ≤ 1/8 the solution of u = 1 + εu² near 1 has expansion
1 + ε with a certified quadratic error bound on the entire parameter interval. -/
theorem exists_unique_expansion (ε : ℝ) (hε : |ε| ≤ 1/8) :
    ∃ u ∈ closedBall (1:ℝ) 1, u = 1 + ε*u^2 ∧
      (∀ v ∈ closedBall (1:ℝ) 1, v = 1 + ε*v^2 → v = u) ∧
      |u - (1+ε)| ≤ (17/4)*ε^2 := by
  let T (x : ℝ) := 1+ε*x^2
  let K : ℝ≥0 := 1/2
  have hk : (K : ℝ) = 1/2 := by norm_num [K]
  have hK : K < 1 := by norm_num [K]
  have bound (v : ℝ) (hv : v ∈ closedBall (1:ℝ) 1) : |v| ≤ 2 := by
    have hh := abs_le.mp (show |v-1| ≤ 1 from hv)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hl : LipschitzOnWith K T (closedBall 1 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have he : T x - T y = ε * (x+y) * (x-y) := by dsimp [T]; ring
    rw [Real.dist_eq, he, abs_mul, abs_mul, Real.dist_eq, hk]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hh : |x+y| ≤ 4 := (abs_add_le x y).trans (by linarith [bound x hx,bound y hy])
    nlinarith [mul_le_mul hε hh (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/8)]
  have hs : dist (T 1) 1 + (K : ℝ)*1 ≤ 1 := by
    simp only [T, one_pow, mul_one, Real.dist_eq, add_sub_cancel_left, hk]
    linarith
  obtain ⟨u, hu, hf, huniq, herr⟩ := PDELib.Perturbation.Certificate.closedBall_fixedPoint T 1
    (show (0:ℝ) ≤ 1 by norm_num) hK hl hs
  refine ⟨u,hu,hf.symm,fun v hv he => huniq v hv he.symm,?_⟩
  have hp : 1+ε ∈ closedBall (1:ℝ) 1 := by
    change |1+ε-1| ≤ 1
    simpa using (hε.trans (by norm_num : (1:ℝ)/8 ≤ 1))
  have he : 1+ε-T (1+ε) = -(ε^2*(2+ε)) := by dsimp [T]; ring
  have h₂ : |2+ε| ≤ 17/8 := (abs_add_le _ _).trans (by rw [abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith)
  have h := herr (1+ε) hp
  rw [Real.dist_eq, abs_sub_comm, Real.dist_eq, he, abs_neg, abs_mul,
    abs_of_nonneg (sq_nonneg ε), hk] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1-1/2)]
  exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg ε)).trans_eq (by ring)
end PDELib.Examples.QuadraticBranch
