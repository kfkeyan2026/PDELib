module
public import PDELibNextR3.Elliptic.GreenHarmonicLift
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Identifying Poisson forcing with interior regularity alone

The representative may be singular at the boundary, and the open set may
be unbounded. Compactly supported tests only use classical regularity on
their own supports. Private PDELib research, using the integration by parts
theorem of the DifferentialGeometry contributors and Mathlib test separation. -/
@[expose] public noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open PDELib.FunctionSpaces.Sobolev PDELib.External.DifferentialGeometry.Analysis
open PDELib.Elliptic.DistributionalInequalities
namespace PDELib.Elliptic.WeakPoissonInteriorLoad
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem parts {z : X → ℝ} (hΩ : IsOpen Ω) (hz : ContDiffOn ℝ 2 z Ω) (φ : H1Test Ω) :
    (∫ x in Ω, z x * Laplacian.laplacian φ.toFun x) =
      ∫ x in Ω, Laplacian.laplacian z x * φ.toFun x := by
  have hp := integral_smul_laplacian_eq_integral_laplacian_smul (μ := volume)
    (φ.smooth.of_le (by simp) : ContDiff ℝ 2 φ.toFun) φ.compact
    (f := z) (fun x hx => hz.contDiffAt (hΩ.mem_nhds (φ.support_subset hx)))
  rw [ViscosityPoisson.testIntegral]
  calc
    _ = ∫ x, z x * Laplacian.laplacian φ.toFun x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (f := Laplacian.laplacian φ.toFun)
        (fun ht => hx (φ.support_subset (tsupport_laplacian_subset _ ht))), mul_zero]
    _ = _ := by simpa only [smul_eq_mul, mul_comm] using hp.symm

theorem eq_neg_laplacian (hΩ : IsOpen Ω) {f : DomainL2 Ω} {u : H10 hΩ} {z : X → ℝ}
    (hu : SemilinearBarriers.Solves hΩ u f) (hz : ContDiffOn ℝ 2 z Ω)
    (huz : H10.toL2 hΩ u =ᵐ[volume.restrict Ω] z) :
    (f : X → ℝ) =ᵐ[volume.restrict Ω] fun x => -Laplacian.laplacian z x := by
  let D := Laplacian.laplacian z
  have hD : ContinuousOn D Ω := fun _ hx =>
    (hz.contDiffAt (hΩ.mem_nhds hx)).continuousAt_laplacian.continuousWithinAt
  have hf := ((Lp.memLp f).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  have he := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume.restrict Ω)
    (hf.add (hD.locallyIntegrableOn hΩ.measurableSet)) (fun g hg hc hs => by
      let φ : H1Test Ω := ⟨g,hg,hc,hs⟩
      have htest := hu (WeakComparison.test hΩ φ)
      rw [weak_pairing,load_pairing,ViscosityPoisson.negativeLaplacian_congr huz,
        negativeLaplacian,GreenHarmonicLift.test_trace,parts hΩ hz] at htest
      change -(∫ x in Ω, D x * g x) = ∫ x in Ω, f x * g x at htest
      have hprod : Continuous (fun x => g x * D x) :=
        (hg.continuous.continuousOn.mul hD).continuous_of_tsupport_subset hΩ
          (tsupport_mul_subset_left.trans hs)
      have i₁ : IntegrableOn (fun x => g x * f x) Ω := φ.memLp.integrable_mul (Lp.memLp f)
      have i₂ : IntegrableOn (fun x => g x * D x) Ω :=
        (hprod.integrable_of_hasCompactSupport hc.mul_right).integrableOn
      simp only [smul_eq_mul,Pi.add_apply,mul_add]
      rw [integral_add i₁ i₂]
      simp_rw [mul_comm (g _)]
      linarith)
  filter_upwards [he, ae_restrict_mem (μ := volume) hΩ.measurableSet] with x hx hmem
  have hx' : f x + D x = 0 := hx hmem
  change f x = -D x
  linarith
end PDELib.Elliptic.WeakPoissonInteriorLoad
