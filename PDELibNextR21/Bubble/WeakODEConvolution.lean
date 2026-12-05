import PDELib.External.DifferentialGeometry.Analysis.Integration.Convolution.Laplacian
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local weak second derivatives and actual mollification

Original private PDELib R21 proofs, 2026; implementation: weak_ode_r21.
Reuses Mathlib (bump convolution, real Laplacian and mean value theorem) and
qinz1yang/DifferentialGeometry's accepted convolution differentiation tools.
Original authors and licenses remain as recorded in inherited provenance.
For the commissioning researcher's personal scientific use; no publication.
-/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open PDELib.External.DifferentialGeometry.Analysis
open scoped Topology ContDiff Convolution
namespace PDELibNextR21.WeakODEConvolution

/-- Actual local distributional equation, tested against compact C² functions. -/
def WeakSecondOn (u f : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Iio T →
    (∫ y, deriv (deriv φ) y * u y) = ∫ y, φ y * f y

/-- Locality of the weak equation is sufficient when the translated smoothing
kernel is supported in that same open half-line. -/
theorem convolution_second {u f κ : ℝ → ℝ} {T x : ℝ}
    (hu : LocallyIntegrable u volume) (hw : WeakSecondOn u f T)
    (hκ : ContDiff ℝ 2 κ) (hc : HasCompactSupport κ)
    (hs : tsupport (fun y => κ (x-y)) ⊆ Iio T) :
    deriv (deriv (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] u)) x =
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) x := by
  have ht : ContDiff ℝ 2 (fun y : ℝ => κ (x-y)) :=
    hκ.comp (contDiff_const.sub contDiff_id)
  have hct : HasCompactSupport (fun y : ℝ => κ (x-y)) :=
    hc.comp_homeomorph (Homeomorph.subLeft x)
  have hh := hw (fun y => κ (x-y)) ht hct hs
  have hhΔ : (∫ y, Laplacian.laplacian (fun y => κ (x-y)) y * u y) =
      ∫ y, κ (x-y) * f y := by
    simpa only [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ,
      iteratedDeriv_zero] using hh
  have hl : Laplacian.laplacian (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] u) x =
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) x := by
    rw [MeasureTheory.laplacian_convolution_left _ hc hκ hu,
      ← convolution_flip, ← convolution_flip
        (L := ContinuousLinearMap.lsmul ℝ ℝ) (f := κ) (g := f)]
    simpa only [convolution_def, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      laplacian_comp_const_sub, laplacian_eq_iteratedDeriv_real,
      iteratedDeriv_succ, iteratedDeriv_zero] using hhΔ
  simpa only [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ,
    iteratedDeriv_zero] using hl

/-- A genuine compact mollifier becomes an admissible local test below the
outer endpoint minus its support radius. -/
theorem shifted_bump_support (κ : ContDiffBump (0 : ℝ)) {T x : ℝ}
    (hx : x < T-κ.rOut) :
    tsupport (fun y => κ.normed volume (x-y)) ⊆ Iio T := by
  intro y hy
  have hpre := tsupport_comp_subset_preimage (κ.normed volume)
    (show Continuous (fun y : ℝ => x-y) by fun_prop) hy
  change x-y ∈ tsupport (κ.normed volume) at hpre
  rw [κ.tsupport_normed_eq] at hpre
  have habs : |x-y| ≤ κ.rOut := by simpa [Real.dist_eq] using hpre
  have hlow := (abs_le.mp habs).1
  exact (show y < T by linarith)

/-- The local weak equation implies the actual second derivative identity for
every compact normalized mollification strictly inside the domain. -/
theorem bump_second {u f : ℝ → ℝ} {T : ℝ}
    (hu : LocallyIntegrable u volume) (hw : WeakSecondOn u f T)
    (κ : ContDiffBump (0 : ℝ)) {x : ℝ} (hx : x < T-κ.rOut) :
    deriv (deriv (κ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] u)) x =
      (κ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) x :=
  convolution_second hu hw κ.contDiff_normed
    κ.hasCompactSupport_normed (shifted_bump_support κ hx)

end PDELibNextR21.WeakODEConvolution
