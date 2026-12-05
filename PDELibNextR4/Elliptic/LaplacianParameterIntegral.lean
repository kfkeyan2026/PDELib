module
public import PDELib.External.OpenAI.Analysis.PDE.Schauder.Calculus.Schauder.Poisson
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Laplacians of compact parameter integrals

Twice differentiating under a compact parameter integral commutes
with the physical Euclidean Laplacian. The parameter compact set need not have
an interior, and the parameter measure need only be finite on compacts. The trace uses the coordinate Hessian formula from OpenAI/math. -/
@[expose] public noncomputable section
open MeasureTheory Set Metric Filter InnerProductSpace
open scoped Topology
namespace PDELib.Elliptic
open PDELib.External.OpenAI.Analysis.PDE.Schauder
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

private theorem compact_slice_integrable {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {U : Set X} {K : Set Y} (hK : IsCompact K) {F : X → Y → Z}
    (hF : ContDiffOn ℝ 0 F.uncurry (U ×ˢ K)) {x : X} (hx : x ∈ U) : IntegrableOn (F x) K μ :=
  (hF.continuousOn.uncurry_left x hx).integrableOn_compact hK

set_option backward.isDefEq.respectTransparency false in
theorem laplacian_setIntegral {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {U : Set X} {K : Set Y} (hU : IsOpen U) (hK : IsCompact K) {F : X → Y → ℝ}
    (hF : ContDiffOn ℝ 2 F.uncurry (U ×ˢ K)) {x : X} (hx : x ∈ U) :
    Laplacian.laplacian (fun y => ∫ a in K, F y a ∂μ) x =
      ∫ a in K, Laplacian.laplacian (fun y => F y a) x ∂μ := by
  let D (y : X) (a : Y) := fderiv ℝ (fun z => F z a) y
  let DD (y : X) (a : Y) := fderiv ℝ (fun z => D z a) y
  have hD : ContDiffOn ℝ 1 D.uncurry (U ×ˢ K) := hF.fderiv_left hU (n := 1)
  have hDD : ContDiffOn ℝ 0 DD.uncurry (U ×ˢ K) := hD.fderiv_left hU (n := 0)
  have he (y : X) (hy : y ∈ U) :
      fderiv ℝ (fun z => ∫ a in K, F z a ∂μ) y = ∫ a in K, D y a ∂μ :=
    (hasFDerivAt_integral_of_contDiffOn (hU.mem_nhds hy) hK hK.measure_ne_top
      (Subset.rfl) (hF.of_le (by decide) : ContDiffOn ℝ 1 F.uncurry _)).fderiv
  have he' : fderiv ℝ (fun z => ∫ a in K, F z a ∂μ) =ᶠ[𝓝 x] (fun y => ∫ a in K, D y a ∂μ) := by
    filter_upwards [hU.mem_nhds hx] with y hy using he y hy
  have hsecond : fderiv ℝ (fderiv ℝ (fun z => ∫ a in K, F z a ∂μ)) x = ∫ a in K, DD x a ∂μ := by
    rw [he'.fderiv_eq]
    exact (hasFDerivAt_integral_of_contDiffOn (hU.mem_nhds hx) hK hK.measure_ne_top
      (Subset.rfl) hD).fderiv
  have hi := compact_slice_integrable (μ := μ) hK (F := DD) hDD hx
  let e (i : Fin d) := EuclideanSpace.single i (1 : ℝ)
  have hfirstC (i : Fin d) : ContDiffOn ℝ 0 (fun p : X × Y => DD p.1 p.2 (e i)) (U ×ˢ K) :=
    hDD.clm_apply contDiffOn_const
  have hdiagC (i : Fin d) : ContDiffOn ℝ 0 (fun p : X × Y => DD p.1 p.2 (e i) (e i)) (U ×ˢ K) :=
    (hfirstC i).clm_apply contDiffOn_const
  have hfirst (i : Fin d) := compact_slice_integrable (μ := μ) hK
    (F := fun y a => DD y a (e i)) (hfirstC i) hx
  have hdiag (i : Fin d) := compact_slice_integrable (μ := μ) hK
    (F := fun y a => DD y a (e i) (e i)) (hdiagC i) hx
  have htrace (i : Fin d) : ((∫ a in K, DD x a ∂μ) (e i)) (e i) =
      ∫ a in K, DD x a (e i) (e i) ∂μ := by
    calc
      _ = (∫ a in K, DD x a (e i) ∂μ) (e i) :=
        congrArg (fun L : X →L[ℝ] ℝ => L (e i)) (ContinuousLinearMap.integral_apply hi (e i))
      _ = _ := ContinuousLinearMap.integral_apply (hfirst i) (e i)
  simp only [laplacian_coordinate, hsecond]
  change ∑ i : Fin d, ((∫ a in K, DD x a ∂μ) (e i)) (e i) =
    ∫ a in K, ∑ i : Fin d, DD x a (e i) (e i) ∂μ
  simp_rw [htrace]
  exact (integral_finsetSum Finset.univ (fun i _ => hdiag i)).symm

end PDELib.Elliptic
