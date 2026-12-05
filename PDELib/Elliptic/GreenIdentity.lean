module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import PDELib.External.OpenAI.Analysis.PDE.Green.GreenReal
public import PDELib.External.OpenAI.Analysis.PDE.Green.BoxGreen
public import PDELib.External.OpenAI.Analysis.PDE.Green.RegularBoundary

/-! Green identities for tests and tangential flux at regular level sets. -/
public section
namespace PDELib.Elliptic.GreenIdentity
export PDELib.External.OpenAI.Analysis.PDE.Green (integral_directional_by_parts
  integral_divergence_by_parts integral_divergence_box_zero integral_product_divergence_box
  integral_divergence_zero_of_tangent)
open MeasureTheory InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The energy form of Green's identity for a compactly supported C¹ test.
No decay assumption on the C² function is needed. -/
theorem gradient_laplacian {μ : Measure E} [μ.IsAddHaarMeasure]
    {φ u : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hu : ContDiff ℝ 2 u) :
    (∫ x, inner ℝ (gradient φ x) (gradient u x) ∂μ) =
      ∫ x, φ x * (-Laplacian.laplacian u x) ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  let F := fun i x => fderiv ℝ u x (b i)
  have hF (i) : ContDiff ℝ 1 (F i) :=
    (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hh := integral_divergence_by_parts (μ := μ) hφ hc b F hF
  have hsum (x : E) : (∑ i, fderiv ℝ (F i) x (b i)) = Laplacian.laplacian u x := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [F]
    rw [fderiv_clm_apply ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
      (differentiableAt_const _)]
    simp [iteratedFDeriv_two_apply]
  have hinner (x : E) : (∑ i, fderiv ℝ φ x (b i) * F i x) = inner ℝ (gradient φ x) (gradient u x) := by
    convert b.sum_inner_mul_inner (gradient φ x) (gradient u x) using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_gradient_left, real_inner_comm (gradient u x) (b i), inner_gradient_left]
  simp_rw [hsum, hinner] at hh
  simp_rw [mul_neg, integral_neg, hh, neg_neg]
end PDELib.Elliptic.GreenIdentity
