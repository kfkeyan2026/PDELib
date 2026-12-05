module

public import PDELibNextR2.FunctionSpaces.Caratheodory
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Directional derivatives of spatial superposition in L²

Scalar differentiability at zero almost everywhere gives strong L²
differentiability along every fixed direction, by dominated convergence. -/
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal InnerProductSpace
namespace PDELib.FunctionSpaces.Caratheodory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {L : ℝ≥0}

theorem weighted_mem (a : α → ℝ) (ha : Measurable a) (hb : ∀ᵐ x ∂μ, |a x| ≤ L)
    (v : Lp ℝ 2 μ) : MemLp (fun x => a x * v x) 2 μ := by
  apply (Lp.memLp v).of_le_mul (c := (L : ℝ)) (ha.aemeasurable.mul (Lp.memLp v).aemeasurable).aestronglyMeasurable
  filter_upwards [hb] with x hx
  simpa only [Pi.mul_apply, Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg (v x))

/-- Pointwise multiplication by a bounded measurable coefficient in L². -/
def weighted (a : α → ℝ) (ha : Measurable a) (hb : ∀ᵐ x ∂μ, |a x| ≤ L) (v : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (weighted_mem a ha hb v).toLp _

theorem coe_weighted (a : α → ℝ) (ha : Measurable a) (hb : ∀ᵐ x ∂μ, |a x| ≤ L) (v : Lp ℝ 2 μ) :
    ⇑(weighted a ha hb v) =ᵐ[μ] fun x => a x * v x := MemLp.coeFn_toLp _

/-- The Gâteaux derivative at the zero function in the specified direction.
The derivative field can be bounded and measurable with spatial jumps. -/
theorem derivative_on_ray (F : Caratheodory μ L) (a : α → ℝ) (ha : Measurable a)
    (hb : ∀ᵐ x ∂μ, |a x| ≤ L) (hd : ∀ᵐ x ∂μ, HasDerivAt (F.reaction x) (a x) 0)
    (v : Lp ℝ 2 μ) : HasDerivAt (fun t : ℝ => F.onL2 (t • v)) (weighted a ha hb v) 0 := by
  let W := weighted a ha hb v
  let z (t : ℝ) := t⁻¹ • (F.onL2 (t • v) - F.onL2 0) - W
  let P (t : ℝ) (x : α) := t⁻¹ * (F.reaction x (t * v x) - F.reaction x 0) - a x * v x
  have rep (t : ℝ) : ⇑(z t) =ᵐ[μ] P t := by
    filter_upwards [Lp.coeFn_sub (t⁻¹ • (F.onL2 (t • v) - F.onL2 0)) W,
      Lp.coeFn_smul t⁻¹ (F.onL2 (t • v) - F.onL2 0), Lp.coeFn_sub (F.onL2 (t • v)) (F.onL2 0),
      F.coe_onL2 (t • v), F.coe_onL2 0, Lp.coeFn_smul t v, Lp.coeFn_zero ℝ 2 μ,
      coe_weighted a ha hb v] with x h1 h2 h3 h4 h5 h6 h7 h8
    change ((t⁻¹ • (F.onL2 (t • v) - F.onL2 0) - W : Lp ℝ 2 μ) x) = _
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2,h3,h4,h5,h6,h7,Pi.zero_apply,W,h8,P] using h1
  have pm (t : ℝ) := (Lp.memLp (z t)).aestronglyMeasurable.congr (rep t)
  have lim : ∀ᵐ x ∂μ, Tendsto (fun t : ℝ => P t x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    filter_upwards [hd] with x hx
    have hdv : HasDerivAt (fun t : ℝ => F.reaction x (t * v x)) (a x * v x) 0 := by
      apply HasDerivAt.comp (h₂ := F.reaction x) (h := fun t : ℝ => t * v x) 0
      · simpa using hx
      · simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (v x)
    have hp := (hdv.tendsto_slope_zero.sub_const (a x * v x)).pow 2
    simpa [P, smul_eq_mul] using hp
  let bound (x : α) := ((2 * (L : ℝ)) * |v x|) ^ 2
  have bint : Integrable bound μ := ((Lp.memLp v).norm.const_mul (2 * (L : ℝ))).integrable_sq
  have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᵐ x ∂μ, ‖P t x ^ 2‖ ≤ bound x := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t ≠ 0 := ht
    filter_upwards [F.lipschitz_ae,hb] with x hx hax
    have q : |t⁻¹ * (F.reaction x (t * v x) - F.reaction x 0)| ≤ L * |v x| := by
      rw [abs_mul, abs_inv]
      have hh := hx.dist_le_mul (t * v x) 0
      simp only [Real.dist_eq, sub_zero, abs_mul] at hh
      calc |t|⁻¹ * _ ≤ |t|⁻¹ * ((L : ℝ) * (|t| * |v x|)) :=
             mul_le_mul_of_nonneg_left hh (by positivity)
           _ = L * |v x| := by field_simp
    have hr : |P t x| ≤ 2 * (L : ℝ) * |v x| := by
      apply (abs_sub _ _).trans
      rw [abs_mul (a x)]
      linarith [mul_le_mul_of_nonneg_right hax (abs_nonneg (v x))]
    simpa only [bound, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (P t x)), sq_abs] using
      pow_le_pow_left₀ (abs_nonneg (P t x)) hr 2
  have hint := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun t => (pm t).pow 2) hbound bint lim
  have hsq (t : ℝ) : ‖z t‖ ^ 2 = ∫ x, P t x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [rep t] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx, pow_two]
  have hn : Tendsto (fun t => ‖z t‖) (𝓝[≠] 0) (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hint
    change Tendsto (fun t => √(∫ x, P t x ^ 2 ∂μ)) (𝓝[≠] 0) (𝓝 (√(∫ _, (0 : ℝ) ∂μ))) at h
    simpa only [← hsq, Real.sqrt_sq (norm_nonneg _), integral_zero, Real.sqrt_zero] using h
  have hz : Tendsto z (𝓝[≠] 0) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hn
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa [z, W] using hz.add_const W

end PDELib.FunctionSpaces.Caratheodory
