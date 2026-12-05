module
public import PDELib.External.OpenAI.Analysis.PDE.Elliptic.NegativeABP

/-! # ABP estimate for a fully nonlinear nondivergence operator
For a classical state, dependence on the Hessian can be nonlinear and
inhomogeneous. Positive increments dominate the trace by the stated lower
ellipticity constant. The estimate only integrates the excess forcing on
negative contact points. The contact measure and determinant estimates are
the archived OpenAI/math results credited in the imported module. -/
@[expose] public noncomputable section
open Set MeasureTheory Measure InnerProductSpace
open PDELib.External.OpenAI.Analysis.PDE.Elliptic
namespace PDELib.Elliptic.FullyNonlinearABP
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise lower ellipticity for a nonlinear function of the Hessian. -/
def LowerElliptic (F : E → (E →L[ℝ] E) → ℝ) (lam : ℝ) : Prop :=
  ∀ x A B, B.toLinearMap.IsPositive →
    F x A + lam * LinearMap.trace ℝ E B.toLinearMap ≤ F x (A+B)

/-- Lower ellipticity is stable under Bellman maxima and Isaacs minima. -/
theorem LowerElliptic.max {F G : E → (E →L[ℝ] E) → ℝ} {lam : ℝ}
    (hf : LowerElliptic F lam) (hg : LowerElliptic G lam) :
    LowerElliptic (fun x A => max (F x A) (G x A)) lam := by
  intro x A B hB
  rw [← max_add_add_right]
  exact max_le_max (hf x A B hB) (hg x A B hB)

theorem LowerElliptic.min {F G : E → (E →L[ℝ] E) → ℝ} {lam : ℝ}
    (hf : LowerElliptic F lam) (hg : LowerElliptic G lam) :
    LowerElliptic (fun x A => min (F x A) (G x A)) lam := by
  intro x A B hB
  rw [← min_add_add_right]
  exact min_le_min (hf x A B hB) (hg x A B hB)

variable [FiniteDimensional ℝ E]

/-- The matrix trace of an elliptic coefficient field supplies the atomic
linear controlled operators, including measurable or rough coefficients. -/
theorem trace_lowerElliptic (A : E → E →L[ℝ] E) {lam : ℝ}
    (ha : ∀ x v, lam * ‖v‖^2 ≤ inner ℝ v (A x v)) :
    LowerElliptic (fun x H => LinearMap.trace ℝ E ((A x).comp H).toLinearMap) lam := by
  intro x H B hB
  change LinearMap.trace ℝ E ((A x).comp H).toLinearMap + _ ≤
    LinearMap.trace ℝ E ((A x).comp (H + B)).toLinearMap
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.toLinearMap_add, map_add]
  exact add_le_add_right (trace_comp_lower_of_positive (A x) B hB (ha x)) _

variable [MeasurableSpace E] [BorelSpace E]

/-- The dimension-power ABP bound for classical sub-level contacts.
Only the original nonlinear residual bound in the interior and its structural
ellipticity enter. The forcing is measured relative to F(x,0). -/
theorem contact_bound (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {u : E → ℝ} (hu : ContDiff ℝ 2 u) {x₀ : E} (hx : x₀ ∈ K) (hneg : u x₀ < 0)
    (hbdy : ∀ x ∈ K, x ∉ interior K → 0 ≤ u x) {R : ℝ} (hR : 0 < R)
    (hr : ∀ x ∈ K, ‖x-x₀‖ ≤ R) (F : E → (E →L[ℝ] E) → ℝ)
    {lam : ℝ} (hl : 0 < lam) (hell : LowerElliptic F lam) (g : E → ℝ)
    (hpde : ∀ x ∈ interior K, F x (fderiv ℝ (gradient u) x) ≤ g x) :
    ENNReal.ofReal (-u x₀/R)^Module.finrank ℝ E * μ (Metric.ball (0:E) 1) ≤
      ∫⁻ x in negativeContactSet K u, ENNReal.ofReal ((max (g x-F x 0) 0/lam)^Module.finrank ℝ E) ∂μ := by
  have h := negative_contact_measure_le_hessian_determinant μ hK hu hx hneg hbdy hR hr
  rw [addHaar_ball_of_pos μ 0 (div_pos (neg_pos.mpr hneg) hR),
    ENNReal.ofReal_pow (div_pos (neg_pos.mpr hneg) hR).le] at h
  refine h.trans (setLIntegral_mono' (measurableSet_negativeContactSet hu) ?_)
  intro x hxc
  have hpos := fderiv_gradient_isPositive_of_contact hu hxc.1
  have htrace := hell x 0 _ hpos
  rw [zero_add, trace_fderiv_gradient hu x] at htrace
  have hd : 0 ≤ Laplacian.laplacian u x := by
    rw [← trace_fderiv_gradient hu x]
    exact hpos.trace_nonneg
  have hb : Laplacian.laplacian u x ≤ max (g x-F x 0) 0/lam := by
    apply (le_div_iff₀ hl).mpr
    linarith [hpde x hxc.1.1,le_max_left (g x-F x 0) 0]
  exact ENNReal.ofReal_le_ofReal
    ((abs_det_fderiv_gradient_le_laplacian_pow hu hxc.1).trans (pow_le_pow_left₀ hd hb _))

end PDELib.Elliptic.FullyNonlinearABP
