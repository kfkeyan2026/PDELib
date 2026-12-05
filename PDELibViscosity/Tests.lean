module

public import PDELibNextR2.Elliptic.DistributionalComparison

/-! Coordinate tests for viscosity and distributional Poisson equations. -/
@[expose] public noncomputable section
open MeasureTheory Filter Set
namespace PDELib.Elliptic.ViscosityPoisson
open PDELib.FunctionSpaces.Sobolev DistributionalInequalities
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Euclidean Hessian trace on an unbundled smooth contact test. -/
def testTrace (ψ : E → ℝ) (x : E) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

/-- Viscosity subsolution, tested with smooth functions touching from above. -/
def IsSubsolution (Ω : Set (EuclideanSpace ℝ (Fin d))) (u f : E → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
    IsLocalMax (fun y => u y - ψ y) x → -testTrace ψ x ≤ f x

/-- Viscosity supersolution, tested with smooth functions touching from below. -/
def IsSupersolution (Ω : Set (EuclideanSpace ℝ (Fin d))) (u f : E → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
    IsLocalMin (fun y => u y - ψ y) x → f x ≤ -testTrace ψ x

theorem testTrace_neg (ψ : E → ℝ) (x : E) : testTrace (-ψ) x = -testTrace ψ x := by
  have hneg : fderiv ℝ (-ψ) = -(fderiv ℝ ψ) := funext fun _ => fderiv_neg
  simp only [testTrace, hneg, fderiv_neg, neg_apply, Finset.sum_neg_distrib]

theorem IsSupersolution.neg {u f : E → ℝ} (hv : IsSupersolution Ω u f) :
    IsSubsolution Ω (-u) (-f) := by
  intro x hx ψ hs hm
  have hmin : IsLocalMin (fun y => u y - (-ψ) y) x := by
    filter_upwards [hm] with y hy
    change -u y - ψ y ≤ -u x - ψ x at hy
    change u x - -ψ x ≤ u y - -ψ y
    linarith
  have h := hv x hx (-ψ) hs.neg hmin
  rw [testTrace_neg, neg_neg] at h
  exact neg_le_neg h

theorem partialTest_twice (φ : H1Test Ω) (x : E) (i : Fin d) :
    (partialTest (partialTest φ i) i).toFun x =
      fderiv ℝ (fderiv ℝ φ.toFun) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ.toFun) x :=
    ((φ.smooth.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x
  change fderiv ℝ (fun y => (fderiv ℝ φ.toFun y) (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) = _
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- A compact test or any of its partial derivatives has the same integral on
the physical domain and on the ambient space when multiplied by an arbitrary function. -/
theorem testIntegral (u : E → ℝ) (φ : H1Test Ω) :
    (∫ x in Ω, u x * φ.toFun x) = ∫ x, u x * φ.toFun x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (f := φ.toFun) (fun ht => hx (φ.support_subset ht)), mul_zero]

theorem integrable_mul_test (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyLipschitzOn Ω u) (φ : H1Test Ω) :
    IntegrableOn (fun x => u x * φ.toFun x) Ω :=
  (((hu.continuousOn.mul φ.smooth.continuous.continuousOn).continuous_of_tsupport_subset hΩ
    (tsupport_mul_subset_right.trans φ.support_subset)).integrable_of_hasCompactSupport φ.compact.mul_left).integrableOn

theorem negativeLaplacian_eq_trace (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyLipschitzOn Ω u) (φ : H1Test Ω) :
    negativeLaplacian u φ = -(∑ i : Fin d, ∫ x, u x *
      fderiv ℝ (fderiv ℝ φ.toFun) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) := by
  have hint (i : Fin d) := integrable_mul_test hΩ hu (partialTest (partialTest φ i) i)
  rw [integrate_test _ _ hint]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [testIntegral]
  simp only [partialTest_twice]

theorem negativeLaplacian_sub (hΩ : IsOpen Ω) {u v : E → ℝ}
    (hu : LocallyLipschitzOn Ω u) (hv : LocallyLipschitzOn Ω v) (φ : H1Test Ω) :
    negativeLaplacian (u - v) φ = negativeLaplacian u φ - negativeLaplacian v φ := by
  have hint (f : E → ℝ) (hf : LocallyLipschitzOn Ω f) (i : Fin d) :=
    integrable_mul_test hΩ hf (partialTest (partialTest φ i) i)
  rw [integrate_test (u - v) φ (hint (u - v) (hu.sub hv)), integrate_test u φ (hint u hu),
    integrate_test v φ (hint v hv)]
  simp_rw [Pi.sub_apply, sub_mul, integral_sub (hint _ hu _) (hint _ hv _)]
  rw [Finset.sum_sub_distrib]
  abel

theorem negativeLaplacian_congr {u v : E → ℝ} (h : u =ᵐ[volume.restrict Ω] v)
    (φ : H1Test Ω) : negativeLaplacian u φ = negativeLaplacian v φ := by
  unfold negativeLaplacian
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

/-- Contraction of the two adjoint coordinate indices yields the ordinary Hessian trace integral. -/
theorem sum_basis_diagonal (b : Module.Basis (Fin d) ℝ E) (u φ : E → ℝ) (k : Fin d) :
    (∑ i, ∑ j, ∫ x, u x * fderiv ℝ (fderiv ℝ
      (fun y => b.repr (b k) i * b.repr (b k) j * φ y)) x (b j) (b i)) =
    ∫ x, u x * fderiv ℝ (fderiv ℝ φ) x (b k) (b k) := by
  classical
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  · intro i _ hi
    simp [Finsupp.single_apply, Ne.symm hi]

end PDELib.Elliptic.ViscosityPoisson
