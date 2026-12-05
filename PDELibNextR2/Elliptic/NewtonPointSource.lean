module
public import PDELib.Elliptic.NewtonPotential
public import PDELib.External.OpenAI.Analysis.PDE.Schauder.Calculus.Schauder.PotentialDerivatives

/-! # Actual point mass for the Euclidean Newton kernel, d ≥ 3

We test against compactly supported C² functions. The scalar constant follows
from the unit-ball volume and the convention −Δ. The convolution differentiations
are reused from OpenAI/math at the commit recorded in PDELib's source inventory.
仅供个人科研。本文件的分布配对证明为 PDELib 新增。 -/
@[expose] public noncomputable section
open MeasureTheory Set Metric InnerProductSpace
open PDELib.External.OpenAI.Analysis.PDE.Schauder
namespace PDELib.Elliptic.NewtonPotential
variable {m : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)

/-- Tracing the differentiated convolution transfers the Laplacian to its load. -/
theorem commute_laplacian (hm : 1 ≤ m) {f : X → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (x : X) :
    newtonianPotential (Laplacian.laplacian f) x = Laplacian.laplacian (newtonianPotential f) x := by
  let e (i : Fin m) := EuclideanSpace.single i (1:ℝ)
  let q (i : Fin m) (y : X) := fderiv ℝ (fderiv ℝ f) y (e i) (e i)
  have hfirst : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hsecond : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := hfirst.fderiv_right (by norm_num)
  have hq (i) : Continuous (q i) :=
    (hsecond.continuous.clm_apply continuous_const).clm_apply continuous_const
  have hcomp (i) : HasCompactSupport (q i) := by
    exact ((hc.fderiv ℝ).fderiv_apply ℝ (e i)).comp_left (g := fun l : X →L[ℝ] ℝ => l (e i)) rfl
  have hi (i) : Integrable (fun y => newtonianKernel m y * q i (x-y)) :=
    newtonianPotential_integrable hm _ (hq i) (hcomp i) _
  rw [laplacian_coordinate]
  simp_rw [second_fderiv_newtonianPotential_apply hm f hf hc]
  unfold newtonianPotential
  simp_rw [laplacian_coordinate, Finset.mul_sum]
  exact integral_finsetSum _ (fun i _ => hi i)

/-- The singular Newton kernel paired with the negative Laplacian of a test is
the test evaluated at the pole. No regularization or boundary term remains. -/
theorem fundamental_pairing (hm : 3 ≤ m) {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (x : X) :
    ((((m:ℝ) * volume.real (ball (0:X) 1) * (m-2))⁻¹) *
      ∫ y : X, ‖y‖ ^ (2-(m:ℝ)) * (-Laplacian.laplacian φ (x-y))) = φ x := by
  have ht := (commute_laplacian (by omega : 1 ≤ m) hφ hc x).trans
    (laplacian_newtonianPotential (by omega) φ hφ hc x)
  unfold newtonianPotential at ht
  simp_rw [newtonianKernel_eq_norm_rpow] at ht
  simp_rw [mul_neg,integral_neg]
  rw [ht]
  have hn := poissonNormalization_ne_zero hm
  unfold poissonNormalization at hn
  have h : ((m:ℝ) * volume.real (ball (0:X) 1) * (m-2)) ≠ 0 := by
    intro eq
    apply hn
    linarith only [eq]
  rw [show (m:ℝ) * volume.real (ball (0:X) 1) * (2-m) =
      -((m:ℝ) * volume.real (ball (0:X) 1) * (m-2)) by ring,
    neg_mul, neg_neg, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

end PDELib.Elliptic.NewtonPotential
