module
public import PDELib.Elliptic.WeakComparison
public import PDELib.External.DifferentialGeometry.Analysis.Integration.Integral.LocalIntegrationByParts

/-! # Distributional inequalities for the Laplacian of a locally Lipschitz function
On an arbitrary Euclidean open set, move both derivatives onto the smooth test
or one derivative onto the locally Lipschitz state. No boundary value, bounded
domain, or global Lipschitz constant is needed. The local integration-by-parts
and Rademacher theorems come from the credited DifferentialGeometry port. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PDELib.Elliptic.DistributionalInequalities
open PDELib.FunctionSpaces.Sobolev
variable {d : ℕ}
variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Coordinate derivative of a compact test, again admissible on the same open set. -/
def partialTest (φ : H1Test Ω) (i : Fin d) : H1Test Ω where
  toFun x := fderiv ℝ φ.toFun x (EuclideanSpace.single i 1)
  smooth := (φ.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  compact := φ.compact.fderiv_apply (𝕜 := ℝ) _
  support_subset := (tsupport_fderiv_apply_subset ℝ _).trans φ.support_subset

/-- Classical Euclidean Laplacian on compact tests. -/
def testLaplacian (φ : H1Test Ω) (x : (EuclideanSpace ℝ (Fin d))) : ℝ := ∑ i, (partialTest (partialTest φ i) i).toFun x

/-- The distribution induced by a locally integrable function paired with minus the test Laplacian. -/
def negativeLaplacian (u : (EuclideanSpace ℝ (Fin d)) → ℝ) (φ : H1Test Ω) : ℝ := -(∫ x in Ω, u x * testLaplacian φ x)

/-- Finitely many component integrals against the classical gradient of the test. -/
def gradientPairing (g : Fin d → (EuclideanSpace ℝ (Fin d)) → ℝ) (φ : H1Test Ω) : ℝ :=
  ∑ i, ∫ x in Ω, g i x * (partialTest φ i).toFun x

/-- Split the Hessian trace before integrating by parts. -/
theorem integrate_test (u : (EuclideanSpace ℝ (Fin d)) → ℝ) (φ : H1Test Ω)
    (hi : ∀ i, IntegrableOn (fun x => u x * (partialTest (partialTest φ i) i).toFun x) Ω) :
    negativeLaplacian u φ = -(∑ i, ∫ x in Ω, u x * (partialTest (partialTest φ i) i).toFun x) := by
  unfold negativeLaplacian testLaplacian
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]

/-- The distributional action equals the a.e. Rademacher gradient pairing. -/
theorem locallyLipschitz_pairing (hΩ : IsOpen Ω) {u : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hu : LocallyLipschitzOn Ω u) (φ : H1Test Ω) :
    negativeLaplacian u φ = gradientPairing (fun i x => fderiv ℝ u x (EuclideanSpace.single i 1)) φ := by
  have hi (i : Fin d) : IntegrableOn (fun x => u x * (partialTest (partialTest φ i) i).toFun x) Ω := by
    let ψ := partialTest (partialTest φ i) i
    exact (((hu.continuousOn.mul ψ.smooth.continuous.continuousOn).continuous_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans ψ.support_subset)).integrable_of_hasCompactSupport ψ.compact.mul_left).integrableOn
  rw [integrate_test u φ hi, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let ψ := partialTest φ i
  have h := PDELib.External.DifferentialGeometry.Analysis.integral_mul_fderiv_eq_neg_lineDeriv_mul_of_locallyLipschitzOn
    (μ := volume) hu (ψ.smooth.of_le (by simp)) ψ.compact ψ.support_subset (EuclideanSpace.single i 1)
  change -(∫ x in Ω, u x * fderiv ℝ ψ.toFun x (EuclideanSpace.single i 1)) = _
  rw [h,neg_neg]
  apply integral_congr_ae
  filter_upwards [hu.ae_differentiableAt (μ := volume) hΩ] with x hx
  rw [hx.lineDeriv_eq_fderiv]

/-- The two independently defined lower inequalities coincide on every nonnegative test. -/
theorem subsolution_iff (hΩ : IsOpen Ω) {u : (EuclideanSpace ℝ (Fin d)) → ℝ} (hu : LocallyLipschitzOn Ω u) (f : (EuclideanSpace ℝ (Fin d)) → ℝ) :
    (∀ φ : H1Test Ω, (∀ x, 0 ≤ φ.toFun x) → negativeLaplacian u φ ≤ ∫ x in Ω, f x * φ.toFun x) ↔
    ∀ φ : H1Test Ω, (∀ x, 0 ≤ φ.toFun x) →
      gradientPairing (fun i x => fderiv ℝ u x (EuclideanSpace.single i 1)) φ ≤ ∫ x in Ω, f x * φ.toFun x := by
  simp only [locallyLipschitz_pairing hΩ hu]

/-- The upper inequalities coincide with the same gradient and sign convention. -/
theorem supersolution_iff (hΩ : IsOpen Ω) {u : (EuclideanSpace ℝ (Fin d)) → ℝ} (hu : LocallyLipschitzOn Ω u) (f : (EuclideanSpace ℝ (Fin d)) → ℝ) :
    (∀ φ : H1Test Ω, (∀ x, 0 ≤ φ.toFun x) → (∫ x in Ω, f x * φ.toFun x) ≤ negativeLaplacian u φ) ↔
    ∀ φ : H1Test Ω, (∀ x, 0 ≤ φ.toFun x) →
      (∫ x in Ω, f x * φ.toFun x) ≤ gradientPairing (fun i x => fderiv ℝ u x (EuclideanSpace.single i 1)) φ := by
  simp only [locallyLipschitz_pairing hΩ hu]

end PDELib.Elliptic.DistributionalInequalities
