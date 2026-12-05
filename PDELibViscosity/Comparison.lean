module

public import PDELibViscosity.Tests
public import PDELibViscosity.External.DifferentialGeometry.Analysis.Viscosity.Distribution

/-! Comparison of two locally Lipschitz viscosity states for the Poisson equation.
The states may share nonzero boundary data. Only their difference must represent
an element of the closure of compactly supported tests in the graph H¹ norm. -/
@[expose] public noncomputable section
open MeasureTheory Filter Set
namespace PDELib.Elliptic.ViscosityPoisson
open PDELib.FunctionSpaces.Sobolev DistributionalInequalities
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- An upper touching-test inequality implies the distributional subsolution inequality.
Neither differentiability of the state nor global Sobolev bounds are assumed. -/
theorem IsSubsolution.distributional {u f : E → ℝ} (hΩ : IsOpen Ω)
    (hu : LocallyLipschitzOn Ω u) (hf : LocallyLipschitzOn Ω f) (hsub : IsSubsolution Ω u f)
    (φ : H1Test Ω) (hφ : ∀ x, 0 ≤ φ.toFun x) :
    negativeLaplacian u φ ≤ ∫ x in Ω, f x * φ.toFun x := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have htest (x : E) (hx : x ∈ Ω) (ψ : E → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      (hm : IsLocalMax (fun y => u y - ψ y) x) :
      -(∑ k, fderiv ℝ (fderiv ℝ ψ) x (b k) (b k)) + fderiv ℝ ψ x 0 + 0 * u x ≤ f x := by
    simpa [testTrace, b] using hsub x hx ψ hψ hm
  have h := PDELib.External.DifferentialGeometry.Analysis.Viscosity.distribution_le_of_upper_tests_of_locallyLipschitzOn
    (μ := volume) b hΩ hu (V := fun k _ => b k) (W := fun _ => 0) (c := fun _ => 0)
    (fun _ => contDiffOn_const) contDiffOn_const (LipschitzWith.const (0 : ℝ)).locallyLipschitz.locallyLipschitzOn hf
    (fun _ _ => b.linearIndependent) htest (φ.smooth.of_le (by simp)) φ.compact φ.support_subset hφ
  simp only [sum_basis_diagonal, map_zero, Finsupp.zero_apply, zero_mul, fderiv_const_apply,
    zero_apply, mul_zero, integral_zero, Finset.sum_const_zero,
    sub_zero, zero_sub, neg_mul, integral_neg] at h
  rw [negativeLaplacian_eq_trace hΩ hu, testIntegral]
  have hle : -(∑ k, ∫ x, u x * fderiv ℝ (fderiv ℝ φ.toFun) x (b k) (b k)) ≤ ∫ x, f x * φ.toFun x := by
    linarith only [h]
  simpa [b] using hle

/-- The lower touching-test inequality supplies the opposite distributional inequality. -/
theorem IsSupersolution.distributional {u f : E → ℝ} (hΩ : IsOpen Ω)
    (hu : LocallyLipschitzOn Ω u) (hf : LocallyLipschitzOn Ω f) (hsup : IsSupersolution Ω u f)
    (φ : H1Test Ω) (hφ : ∀ x, 0 ≤ φ.toFun x) :
    (∫ x in Ω, f x * φ.toFun x) ≤ negativeLaplacian u φ := by
  have h := hsup.neg.distributional hΩ hu.neg hf.neg φ hφ
  simp only [negativeLaplacian, Pi.neg_apply, neg_mul, integral_neg, neg_neg] at h ⊢
  linarith only [h]

/-- Pointwise comparison on every bounded Euclidean open set in dimension greater than two.
The ordered forcing is locally Lipschitz. The common boundary condition is expressed by
a zero-trace H¹ representative of the difference; both individual states may be nonzero there. -/
theorem compare {u v f g : E → ℝ} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) (hu : LocallyLipschitzOn Ω u) (hv : LocallyLipschitzOn Ω v)
    (hf : LocallyLipschitzOn Ω f) (hg : LocallyLipschitzOn Ω g)
    (hfg : f ≤ᵐ[volume.restrict Ω] g) (hsub : IsSubsolution Ω u f) (hsup : IsSupersolution Ω v g)
    (w : H10 hΩ) (hw : H10.toL2 hΩ w =ᵐ[volume.restrict Ω] u - v) :
    ∀ x ∈ Ω, u x ≤ v x := by
  have hnonpos := WeakComparison.nonpos_of_subharmonic hΩ hb hd w (by
    intro φ hφ
    rw [weak_pairing hΩ, negativeLaplacian_congr hw, negativeLaplacian_sub hΩ hu hv]
    apply sub_nonpos.mpr
    refine (hsub.distributional hΩ hu hf φ hφ).trans (le_trans ?_ (hsup.distributional hΩ hv hg φ hφ))
    apply integral_mono_ae (integrable_mul_test hΩ hf φ) (integrable_mul_test hΩ hg φ)
    filter_upwards [hfg] with x hx
    exact mul_le_mul_of_nonneg_right hx (hφ x))
  have hmin : (fun x => min (u x) (v x)) =ᵐ[volume.restrict Ω] u := by
    filter_upwards [hw, hnonpos] with x hx hy
    change H10.toL2 hΩ w x = u x - v x at hx
    exact min_eq_left (sub_nonpos.mp (hx.symm.le.trans hy))
  have hpoint := MeasureTheory.Measure.eqOn_open_of_ae_eq hmin hΩ (hu.continuousOn.inf hv.continuousOn) hu.continuousOn
  intro x hx
  exact (hpoint hx).symm.le.trans (min_le_right _ _)

end PDELib.Elliptic.ViscosityPoisson
