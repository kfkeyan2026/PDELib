module

public import PDELib.External.OpenAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonInverse
public import PDELib.Elliptic.GreenIdentity

/-! # The Newton potential for the negative Laplacian on Euclidean space

In dimension at least three the normalized fundamental solution gives a classical
and weak solution for compactly supported twice continuously differentiable data.
The weak identity only needs one continuous derivative on the test function. 
用 Newton 势给出维数至少三时全空间 Poisson 方程的经典解和弱解。
-/

@[expose] public section
noncomputable section
namespace PDELib.Elliptic.NewtonPotential

open MeasureTheory InnerProductSpace
open PDELib.External.OpenAI.Analysis.PDE.Schauder

variable {m : ℕ}

/-- The normalized Newton potential with the convention `-Δu = f`. -/
def solution (f : EuclideanSpace ℝ (Fin m) → ℝ) : EuclideanSpace ℝ (Fin m) → ℝ :=
  poissonPotential (-f)

/-- The kernel is explicitly `‖y‖^(2-m)`, normalized by the unit-ball volume. -/
theorem solution_eq_integral (f : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    solution f x =
      (((m : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (m - 2))⁻¹) *
        ∫ y : EuclideanSpace ℝ (Fin m), ‖y‖ ^ (2 - (m : ℝ)) * f (x - y) := by
  simp only [solution, poissonPotential, Pi.smul_apply, smul_eq_mul, newtonianPotential,
    newtonianKernel_eq_norm_rpow, Pi.neg_apply, mul_neg, integral_neg, poissonNormalization]
  rw [show (2 - (m : ℝ)) = -((m : ℝ) - 2) by ring]
  simp only [mul_neg, inv_neg, neg_mul, mul_neg, neg_neg]

theorem contDiff_solution (hm : 1 ≤ m) {k : ℕ∞}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ k f) (hc : HasCompactSupport f) :
    ContDiff ℝ k (solution f) :=
  contDiff_poissonPotential hm (-f) hf.neg hc.neg

/-- The potential satisfies the equation at every point. -/
theorem neg_laplacian_solution (hm : 3 ≤ m) {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin m)) :
    -Laplacian.laplacian (solution f) x = f x := by
  simp only [solution, laplacian_poissonPotential hm (-f) hf.neg hc.neg, Pi.neg_apply, neg_neg]

/-- The same explicit solution satisfies the weak Poisson equation. -/
theorem weak_solution (hm : 3 ≤ m) {f φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    (∫ x, inner ℝ (gradient φ x) (gradient (solution f) x)) = ∫ x, φ x * f x := by
  rw [GreenIdentity.gradient_laplacian hφ hcφ (contDiff_solution (by omega) hf hc)]
  simp_rw [neg_laplacian_solution hm hf hc]

/-- Existence of a classical and weak whole-space solution for the same datum. -/
theorem exists_classical_and_weak_solution (hm : 3 ≤ m) {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ u : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 2 u ∧
      (∀ x, -Laplacian.laplacian u x = f x) ∧
      ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        (∫ x, inner ℝ (gradient φ x) (gradient u x)) = ∫ x, φ x * f x :=
  ⟨solution f, contDiff_solution (by omega) hf hc, neg_laplacian_solution hm hf hc,
    fun _ hφ hcφ => weak_solution hm hf hc hφ hcφ⟩

end PDELib.Elliptic.NewtonPotential
