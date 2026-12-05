module
public import PDELibNextR3.Elliptic.GreenHarmonicLift
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Identifying the load from the variational equation
On a bounded open Euclidean set, an L² load of a zero-trace variational
solution with a classical representative is forced to be its negative
Laplacian. Original private PDELib proof using compact-test separation
from Mathlib and the credited physical integration-by-parts formula. -/
@[expose] public noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open PDELib.FunctionSpaces.Sobolev
open PDELib.Elliptic.DistributionalInequalities
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELib.Elliptic.WeakPoissonLoad
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem eq_neg_laplacian (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {f : DomainL2 Ω} {u : H10 hΩ} {z : X → ℝ}
    (hu : SemilinearBarriers.Solves hΩ u f) (hz : ContDiff ℝ 2 z)
    (huz : H10.toL2 hΩ u =ᵐ[volume.restrict Ω] z) :
    (f : X → ℝ) =ᵐ[volume.restrict Ω] fun x => -Laplacian.laplacian z x := by
  let D := Laplacian.laplacian z
  have hD : MemLp D 2 (volume.restrict Ω) := GreenHarmonicLift.continuous_memLp hb
    (continuous_iff_continuousAt.mpr fun x => (hz.contDiffAt (x := x)).continuousAt_laplacian)
  have hF := (Lp.memLp f).add hD
  have he := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume.restrict Ω)
    ((hF.locallyIntegrable (by norm_num)).locallyIntegrableOn Ω) (fun g hg hc hs => by
      let φ : H1Test Ω := ⟨g,hg,hc,hs⟩
      have heq := hu (WeakComparison.test hΩ φ)
      rw [weak_pairing, load_pairing, ViscosityPoisson.negativeLaplacian_congr huz,
        negativeLaplacian, GreenHarmonicLift.test_trace, GreenHarmonicLift.parts hz] at heq
      change -(∫ x in Ω, D x * g x) = ∫ x in Ω, f x * g x at heq
      have hm : MemLp g 2 (volume.restrict Ω) := φ.memLp
      simp only [smul_eq_mul,Pi.add_apply,mul_add]
      rw [integral_add (f := fun x => g x * f x) (g := fun x => g x * D x)
        (hm.integrable_mul (Lp.memLp f)) (hm.integrable_mul hD)]
      simp_rw [mul_comm (g _)]
      linarith)
  filter_upwards [he, ae_restrict_mem (μ := volume) hΩ.measurableSet] with x hx hmem
  have hzero : f x + D x = 0 := hx hmem
  change f x = -D x
  linarith
end PDELib.Elliptic.WeakPoissonLoad
