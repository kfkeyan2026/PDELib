import PDELibNextR13.Bubble.AngularGlobal
import PDELibNextR13.Bubble.PolarSupport

/-!
# Actual angular-cutoff formula for physical weak tests

Original private PDELib R13 proofs, 2026. All cutoff error terms are obtained
from actual derivatives. They are not silently discarded when converting
periodic physical pullbacks to compact logarithmic-cylinder tests. Inherited
Mathlib/PDELib authorship and private-use restrictions remain in force.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace PDELibNextR13.AngularPhysical
open PDELibNextR12.GeneralWeakTest
open PDELibNextR13.PolarDifferential

/-- Actual second derivative of a product of two C² real functions. -/
theorem second_product {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : ℝ) : deriv (deriv (fun s => f s*g s)) x=
      deriv (deriv f) x*g x+2*deriv f x*deriv g x+f x*deriv (deriv g) x := by
  have hf₁ : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg₁ : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf₂ : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hg₂ : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have E : deriv (fun s => f s*g s)=fun s => deriv f s*g s+f s*deriv g s := by
    funext s
    exact deriv_mul (hf₁ s) (hg₁ s)
  rw [E]
  have H := (((hf₂ x).hasDerivAt.mul (hg₁ x).hasDerivAt).add
    ((hf₁ x).hasDerivAt.mul (hg₂ x).hasDerivAt)).deriv
  convert H using 1; ring


/-- The exact second-order cylinder test formula including both cutoff errors. -/
theorem test_cutoff {Φ : ℝ × ℝ → ℝ} {η : ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hη : ContDiff ℝ 2 η) (t θ : ℝ) :
    test (fun z => η z.2*Φ z) (t,θ)=
      η θ*test Φ (t,θ)+2*deriv η θ*first false Φ (t,θ)+
        deriv (deriv η) θ*Φ (t,θ) := by
  have hc : ContDiff ℝ 2 (fun z : ℝ × ℝ => η z.2*Φ z) := (hη.comp contDiff_snd).mul hΦ
  have R : second true (fun z : ℝ × ℝ => η z.2*Φ z) (t,θ)=
      η θ*second true Φ (t,θ) := by
    rw [second_true hc, second_true hΦ]
    simp only [deriv_const_mul_field',deriv_const_mul_field]
  have A : second false (fun z : ℝ × ℝ => η z.2*Φ z) (t,θ)=
      deriv (deriv η) θ*Φ (t,θ)+2*deriv η θ*first false Φ (t,θ)+
        η θ*second false Φ (t,θ) := by
    rw [second_false hc,second_false hΦ]
    rw [←first_false (hΦ.differentiable (by norm_num)) t θ]
    exact second_product hη (angular_contDiff hΦ t) θ
  unfold test
  rw [R,A]
  ring

/-- Exact physical adjoint and explicit cutoff errors for a genuine C² test. -/
theorem physical_test_cutoff {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {f : ℂ → ℝ} {η : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hη : ContDiff ℝ 2 η)
    (t θ : ℝ) : test (fun z => η z.2*pullback δ ξ f z) (t,θ)=
      η θ*(δ*Real.exp t)^2*(Laplacian.laplacian f (point δ ξ t θ)+
        Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ
          (point δ ξ t θ))*f (point δ ξ t θ))+
      2*deriv η θ*first false (pullback δ ξ f) (t,θ)+
        deriv (deriv η) θ*f (point δ ξ t θ) := by
  rw [test_cutoff (pullback_contDiff δ ξ hf) hη,physical_adjoint_pullback hδ ξ hf]
  simp only [pullback]
  ring

/-- The physical bubble adjoint including the exact two angular-cutoff errors.
This is still integrated in logarithmic polar coordinates, not Cartesian area. -/
def physicalCutoff (δ : ℝ) (ξ : ℂ) (f : ℂ → ℝ) (η : ℝ → ℝ)
    (z : ℝ × ℝ) : ℝ :=
  η z.2*(δ*Real.exp z.1)^2*(Laplacian.laplacian f (point δ ξ z.1 z.2)+
    Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ
      (point δ ξ z.1 z.2))*f (point δ ξ z.1 z.2))+
    2*deriv η z.2*first false (pullback δ ξ f) z+
      deriv (deriv η) z.2*f (point δ ξ z.1 z.2)

theorem physicalCutoff_eq {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {f : ℂ → ℝ} {η : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hη : ContDiff ℝ 2 η) :
    physicalCutoff δ ξ f η=test (PolarSupport.chartTest δ ξ f η) := by
  funext z
  exact (physical_test_cutoff hδ ξ hf hη z.1 z.2).symm

open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR9.LocalHighMode (coefficients)
open PDELibNextR10.HighHalfSeries
open PDELibNextR11 HighWeakSeries HighWeakTensor PhysicalWeakSource

/-- True integrability of the actual high response against the explicitly
expanded physical-cutoff adjoint, obtained from physical support assumptions. -/
theorem physical_cutoff_inverse_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} {η : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hη : ContDiff ℝ 2 η)
    (hsf : HasCompactSupport f) (hξ : ξ∉tsupport f) (hsη : HasCompactSupport η)
    (hfdisk : tsupport f ⊆ Metric.closedBall ξ (δ*Real.exp T)) :
    Integrable (fun z : ℝ × ℝ =>
      (series T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) z+
       series T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) z)*
       physicalCutoff δ ξ f η z) cylinderMeasure := by
  rw [physicalCutoff_eq hδ ξ hf hη]
  exact PDELibNextR12.GeneralWeakPhysical.physical_inverse_integrable D hδ ξ S hball hr
    (PolarSupport.chartTest_contDiff δ ξ hf hη)
    (PolarSupport.chartTest_compact_of_physical hδ ξ hsf hξ hsη)
    (PolarSupport.chartTest_cylinder hδ ξ f η hfdisk)

/-- The actual physical high-source pairing is integrable, independently of
any convention for divergent Bochner integrals. -/
theorem physical_cutoff_source_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} {η : ℝ → ℝ}
    (hf : Continuous f) (hη : Continuous η)
    (hsf : HasCompactSupport f) (hξ : ξ∉tsupport f) (hsη : HasCompactSupport η)
    (hfdisk : tsupport f ⊆ Metric.closedBall ξ (δ*Real.exp T)) :
    Integrable (fun z : ℝ × ℝ => highSource δ ξ (physicalData D (δ^2) ξ S) z.1 z.2*
      (η z.2*f (point δ ξ z.1 z.2))) cylinderMeasure := by
  exact PDELibNextR12.GeneralWeakPhysical.physical_source_integrable D hδ ξ S hball hr
    ((hη.comp continuous_snd).mul (hf.comp (point_contDiff δ ξ (n:=0)).continuous))
    (PolarSupport.chartTest_compact_of_physical hδ ξ hsf hξ hsη)
    (PolarSupport.chartTest_cylinder hδ ξ f η hfdisk)

/-- Actual physical-test weak identity with arbitrary compact angular cutoffs.
The physical test is genuinely compact and avoids the center; its finite radial
strip is derived automatically. Both cutoff error terms remain in the formula.
This theorem does not yet identify these integrals with Cartesian area. -/
theorem physical_cutoff_weak (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} {η : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hη : ContDiff ℝ 2 η)
    (hsf : HasCompactSupport f) (hξ : ξ∉tsupport f) (hsη : HasCompactSupport η)
    (hfdisk : tsupport f ⊆ Metric.closedBall ξ (δ*Real.exp T)) :
    (∫z : ℝ × ℝ,
      (series T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) z+
       series T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) z)*
       physicalCutoff δ ξ f η z ∂cylinderMeasure)=
    (∫z : ℝ × ℝ, highSource δ ξ (physicalData D (δ^2) ξ S) z.1 z.2*
      (η z.2*f (point δ ξ z.1 z.2)) ∂cylinderMeasure) := by
  rw [physicalCutoff_eq hδ ξ hf hη]
  exact AngularGlobal.physical_high_weak D hδ ξ S hball hr
    (PolarSupport.chartTest_contDiff δ ξ hf hη)
    (PolarSupport.chartTest_compact_of_physical hδ ξ hsf hξ hsη)
    (PolarSupport.chartTest_cylinder hδ ξ f η hfdisk)

end PDELibNextR13.AngularPhysical
