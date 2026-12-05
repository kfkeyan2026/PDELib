module

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.L2Pullback
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.Chart.AE
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.Multiplier

/-! Actual L2 transport in bounded local coordinates.

These results assemble the existing OpenAI bounded-distortion and L2 pullback
proofs. No Sobolev membership or zero-boundary condition is needed. Continuous
coefficients on a bounded support suffice for multiplication; a global bound
on the coefficient is not an input.
-/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
open PDELib.External.OpenAI.Analysis.PDE.Weak

namespace PDELib.FunctionSpaces.WeakDerivative

variable {X F H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Composition through a genuine bounded chart, followed by zero extension,
preserves L2 for scalar or vector fields without any trace hypothesis. -/
theorem memLp_indicator_comp_chart (μ : Measure X) [μ.IsAddHaarMeasure]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {G P : X → X} (hG : Continuous G) (hP : ContDiff ℝ 1 P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ x ∈ U, P (G x) = x) (hGP : ∀ x ∈ V, G (P x) = x)
    {u : X → F} (hu : MemLp u 2 μ) :
    MemLp (U.indicator (fun x => u (G x))) 2 μ := by
  have hVc : IsCompact (closure V) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hVb.closure
  have hd : Continuous (fun y => (fderiv ℝ P y).det) :=
    ContinuousLinearMap.continuous_det.comp (hP.continuous_fderiv one_ne_zero)
  obtain ⟨C, hC⟩ := hVc.exists_bound_of_continuousOn hd.continuousOn
  have hbound : Measure.map G (μ.restrict U) ≤ ENNReal.ofReal C • μ :=
    chart_map_measure_le_of_fderiv μ hU hV hG (hP.differentiable one_ne_zero)
      hGU hPV hPG hGP (fun y hy => by
        simpa only [Real.norm_eq_abs] using hC y (subset_closure hy))
  let T := chartComposeL2 (F := F) μ μ U hU.measurableSet G hG.measurable
    ENNReal.ofReal_ne_top hbound
  have hT := chartComposeL2_ae μ μ U hU.measurableSet G hG.measurable
    ENNReal.ofReal_ne_top hbound (hu.toLp u)
  have hq := chart_quasiMeasurePreserving μ hU hV hVb hG hP hGU hPV hPG hGP
  have hcomp := (ae_restrict_iff' hU.measurableSet).mp (hq.ae hu.coeFn_toLp)
  refine (memLp_congr_ae ?_).mp (Lp.memLp (T (hu.toLp u)))
  filter_upwards [hT, hcomp] with x hx hc
  rw [hx]
  by_cases hxu : x ∈ U
  · simpa only [indicator_of_mem hxu] using hc hxu
  · simp only [indicator_of_notMem hxu]

/-- Continuous operator coefficients preserve L2 when the field vanishes a.e.
off a bounded set. The bound is obtained on the compact closure of that set. -/
theorem memLp_operator_of_ae_zero_off (μ : Measure X)
    {U : Set X} (hUb : Bornology.IsBounded U)
    (A : X → F →L[ℝ] H) (hA : Continuous A)
    {u : X → F} (hu : MemLp u 2 μ) (hzero : ∀ᵐ x ∂μ, x ∉ U → u x = 0) :
    MemLp (fun x => A x (u x)) 2 μ := by
  have hUc : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hUb.closure
  obtain ⟨C, hC⟩ := hUc.exists_bound_of_continuousOn hA.continuousOn
  apply hu.of_le_mul
  · have hc : Continuous (fun p : (F →L[ℝ] H) × F => p.1 p.2) := by fun_prop
    exact hc.comp_aestronglyMeasurable (hA.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)
  · filter_upwards [hzero] with x hx
    by_cases hxu : x ∈ U
    · exact ((A x).le_opNorm (u x)).trans
        (mul_le_mul_of_nonneg_right (hC x (subset_closure hxu)) (norm_nonneg _))
    · simp only [hx hxu, map_zero, norm_zero, mul_zero, le_refl]

/-- Scalar multiplication version of bounded-support L2 multiplication. -/
theorem memLp_smul_of_ae_zero_off (μ : Measure X)
    {U : Set X} (hUb : Bornology.IsBounded U)
    (a : X → ℝ) (ha : Continuous a)
    {u : X → F} (hu : MemLp u 2 μ) (hzero : ∀ᵐ x ∂μ, x ∉ U → u x = 0) :
    MemLp (fun x => a x • u x) 2 μ := by
  simpa only [smul_apply, ContinuousLinearMap.id_apply] using
    memLp_operator_of_ae_zero_off μ hUb
      (fun x => a x • ContinuousLinearMap.id ℝ F) (ha.smul continuous_const) hu hzero

end PDELib.FunctionSpaces.WeakDerivative
