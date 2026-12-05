module
public import PDELibViscosity.Tests
public import PDELib.Examples.SmallParameterDomain
public import PDELib.External.DifferentialGeometry.Analysis.Integration.Integral.Laplacian
public import PDELib.External.DifferentialGeometry.Analysis.InnerProductSpace.Laplacian
public import PDELib.External.OpenAI.Analysis.PDE.Schauder.Calculus.Schauder.Poisson

/-! # Harmonic correction of a smooth lift in the physical Dirichlet energy space
On a bounded Euclidean open set no boundary smoothness is required. The
distribution of the smooth lift plus its zero-trace correction is harmonic.
The sign and normalization use the positive Dirichlet Laplacian.
Private research. Integration by parts and the coordinate trace are credited
to DifferentialGeometry and OpenAI/math in the PDELib 0.7 source inventory. -/
@[expose] public noncomputable section
open MeasureTheory InnerProductSpace Set
open PDELib.FunctionSpaces.Sobolev PDELib.External.DifferentialGeometry.Analysis
open PDELib.Elliptic.DistributionalInequalities
namespace PDELib.Elliptic.GreenHarmonicLift
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem test_trace (φ : H1Test Ω) :
    testLaplacian φ = Laplacian.laplacian φ.toFun := by
  funext x
  simp only [testLaplacian, ViscosityPoisson.partialTest_twice,
    PDELib.External.OpenAI.Analysis.PDE.Schauder.laplacian_coordinate]

theorem continuous_memLp (hb : Bornology.IsBounded Ω) {g : X → ℝ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict Ω) := by
  apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
  exact ((hg.pow 2).continuousOn.integrableOn_compact
    hb.isCompact_closure).mono_set subset_closure

theorem parts {g : X → ℝ} (hg : ContDiff ℝ 2 g) (φ : H1Test Ω) :
    (∫ x in Ω, g x * Laplacian.laplacian φ.toFun x) =
      ∫ x in Ω, Laplacian.laplacian g x * φ.toFun x := by
  have hφ : ContDiff ℝ 2 φ.toFun := φ.smooth.of_le (by simp)
  have part := integral_smul_laplacian_eq_integral_laplacian_smul (μ := volume) hφ φ.compact
    (fun x _ => hg.contDiffAt (x := x))
  rw [ViscosityPoisson.testIntegral]
  calc
    _ = ∫ x, g x * Laplacian.laplacian φ.toFun x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (f := Laplacian.laplacian φ.toFun)
        (fun ht => hx (φ.support_subset (tsupport_laplacian_subset _ ht))), mul_zero]
    _ = _ := by simpa only [smul_eq_mul, mul_comm] using part.symm

/-- Harmonic extension for smooth ambient boundary data in the variational
Dirichlet class. The result constructs the correction from its Poisson load. -/
theorem harmonic_lift (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 ≤ d)
    {g : X → ℝ} (hg : ContDiff ℝ 2 g) :
    ∃ u : H10 hΩ, ∀ φ : H1Test Ω,
      (∫ x in Ω, (g x + H10.toL2 hΩ u x) * Laplacian.laplacian φ.toFun x) = 0 := by
  have hl : Continuous (Laplacian.laplacian g) :=
    continuous_iff_continuousAt.mpr fun _ => hg.contDiffAt.continuousAt_laplacian
  have hload := continuous_memLp hb hl
  let f := hload.toLp _
  obtain ⟨P,hP⟩ := PDELib.Examples.SmallParameterDomain.inverse hΩ hb hd
  refine ⟨P f, fun φ => ?_⟩
  let u := P f
  have he := ((hP f u).mpr rfl) (WeakComparison.test hΩ φ)
  rw [weak_pairing, load_pairing] at he
  have heq : (∫ x in Ω, f x * φ.toFun x) = ∫ x in Ω, Laplacian.laplacian g x * φ.toFun x := by
    apply integral_congr_ae
    filter_upwards [hload.coeFn_toLp] with x hx
    rw [show f x = Laplacian.laplacian g x from hx]
  rw [heq,negativeLaplacian,test_trace] at he
  have hφ : ContDiff ℝ 2 φ.toFun := φ.smooth.of_le (by simp)
  have ht : Continuous (Laplacian.laplacian φ.toFun) :=
    continuous_iff_continuousAt.mpr fun _ => hφ.contDiffAt.continuousAt_laplacian
  have hm := continuous_memLp hb ht
  have hi₁ : IntegrableOn (fun x => g x * Laplacian.laplacian φ.toFun x) Ω :=
    (continuous_memLp hb hg.continuous).integrable_mul hm
  have hi₂ : IntegrableOn (fun x => H10.toL2 hΩ u x * Laplacian.laplacian φ.toFun x) Ω :=
    (Lp.memLp (H10.toL2 hΩ u)).integrable_mul hm
  change (∫ x in Ω, (g x + H10.toL2 hΩ u x) * Laplacian.laplacian φ.toFun x) = 0
  simp_rw [add_mul]
  rw [integral_add hi₁ hi₂, parts hg]
  linarith

end PDELib.Elliptic.GreenHarmonicLift
