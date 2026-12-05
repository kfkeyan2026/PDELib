import PDELibNextR7.Bubble.MovingProjection
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Actual first-order blow-up expansion of the harmonic projection

Original private PDELib R55 implementation by OpenAI Codex (contributor taylor_r55).
The spatial derivative comes from the accepted Perron harmonic lift; the
projection error is controlled by its proved full-closure quadratic bound.
This is a fixed-centre pointwise limit, not a uniform C¹ remainder or a Robin
identity. Mathlib and inherited PDELib/DifferentialGeometry authorship remains.
No external code is copied and no new analytical hypothesis is introduced.
-/
noncomputable section
open Set Metric Real Filter Topology
namespace PDELibNextR55.ProjectedTaylor
open PDELibNextR7.MovingProjection

/-- The actual exponent occurring in the matched projected density. -/
def exponent (D : Domain) (ξ : ℂ) (δ : ℝ) (y : ℂ) : ℝ :=
  regularLift D ξ (ξ + δ • y) - regularLift D ξ ξ +
    error D (δ ^ 2) ξ (ξ + δ • y)

/-- At every fixed rescaled point the physical point eventually lies inside
its original domain; no property of a chosen extension is needed. -/
theorem affine_eventually_mem {D : Domain} {ξ : ℂ}
    (hξ : ξ ∈ D.region) (y : ℂ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ξ + δ • y ∈ D.region := by
  have hi : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun δ : ℝ => ξ + δ • y) (𝓝[>] 0) (𝓝 ξ) := by
    simpa using ((tendsto_const_nhds (x := ξ)).add
      (hi.smul_const y))
  exact ht.eventually (D.isOpen.mem_nhds hξ)

/-- Spatial first variation of the actual regular harmonic lift. -/
theorem regular_difference_quotient_tendsto {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0 < d) (hsep : Separated D d ξ) (hξ : ξ ∈ D.region) (y : ℂ) :
    Tendsto (fun δ : ℝ =>
      (regularLift D ξ (ξ + δ • y) - regularLift D ξ ξ) / δ)
      (𝓝[>] 0) (𝓝 ((fderiv ℝ (regularLift D ξ) ξ) y)) := by
  have hf : DifferentiableAt ℝ (regularLift D ξ) ξ :=
    ((regularLift_harmonic hd hsep).1 ξ hξ).1.differentiableAt (by norm_num)
  have ha : HasDerivAt (fun δ : ℝ => ξ + δ • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add ξ
  have hf' : HasFDerivAt (regularLift D ξ) (fderiv ℝ (regularLift D ξ) ξ)
      (ξ + (0 : ℝ) • y) := by simpa using hf.hasFDerivAt
  have hh := hf'.comp_hasDerivAt 0 ha
  simpa only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_mul_inv,
    mul_comm] using hh.tendsto_slope_zero_right

/-- The genuine harmonic projection error contributes no first-order term. -/
theorem error_quotient_tendsto_zero {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0 < d) (hsep : Separated D d ξ) (hξ : ξ ∈ D.region) (y : ℂ) :
    Tendsto (fun δ : ℝ => error D (δ ^ 2) ξ (ξ + δ • y) / δ)
      (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hbound : Tendsto (fun δ : ℝ => 2 * δ / d ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hi.const_mul (2 : ℝ)).div_const (d ^ 2))
  apply squeeze_zero_norm' _ hbound
  filter_upwards [self_mem_nhdsWithin, affine_eventually_mem hξ y] with δ hδ hz
  have hp : 0 < δ := hδ
  have he := (error_harmonic_bounds (sq_nonneg δ) hd hsep).2
    (ξ + δ • y) (subset_closure hz)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg he.1 hp.le)]
  calc
    error D (δ ^ 2) ξ (ξ + δ • y) / δ ≤ (2 * δ ^ 2 / d ^ 2) / δ :=
      div_le_div_of_nonneg_right he.2 hp.le
    _ = 2 * δ / d ^ 2 := by field_simp

/-- The first-order expansion uses the actual spatial derivative, without any
unproved identification with a Robin diagonal derivative. -/
theorem exponent_quotient_tendsto {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0 < d) (hsep : Separated D d ξ) (hξ : ξ ∈ D.region) (y : ℂ) :
    Tendsto (fun δ : ℝ => exponent D ξ δ y / δ)
      (𝓝[>] 0) (𝓝 ((fderiv ℝ (regularLift D ξ) ξ) y)) := by
  simpa only [exponent, add_div, add_zero] using
    (regular_difference_quotient_tendsto hd hsep hξ y).add
      (error_quotient_tendsto_zero hd hsep hξ y)

/-- The actual exponent vanishes at every fixed blow-up point. -/
theorem exponent_tendsto_zero {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0 < d) (hsep : Separated D d ξ) (hξ : ξ ∈ D.region) (y : ℂ) :
    Tendsto (fun δ : ℝ => exponent D ξ δ y) (𝓝[>] 0) (𝓝 0) := by
  have ht := (exponent_quotient_tendsto hd hsep hξ y).mul
    (show Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact div_mul_cancel₀ _ (ne_of_gt hδ)

/-- A removable exponential difference quotient permits zero exponents as well
as oscillating signs. No nonvanishing assumption on the numerator is imposed. -/
theorem exponential_quotient_limit {α : Type*} {l : Filter α}
    {v t : α → ℝ} {a : ℝ} (hv : Tendsto v l (𝓝 0))
    (hq : Tendsto (fun x => v x / t x) l (𝓝 a)) :
    Tendsto (fun x => (1 - Real.exp (v x)) / t x) l (𝓝 (-a)) := by
  classical
  let slopeExp := Function.update (fun z : ℝ => (Real.exp z - Real.exp 0) / (z - 0)) 0 1
  have hs : ContinuousAt slopeExp 0 := by
    simpa [slopeExp] using (Real.hasDerivAt_exp 0).continuousAt_div
  have hs0 : slopeExp 0 = 1 := by simp [slopeExp]
  have ht := (hs.tendsto.comp hv).mul hq
  have hid : (fun x => slopeExp (v x) * (v x / t x)) =
      (fun x => (Real.exp (v x) - 1) / t x) := by
    funext x
    by_cases hx : v x = 0
    · simp [hx]
    · simp only [slopeExp, Function.update_of_ne hx, Real.exp_zero, sub_zero]
      field_simp
  simp only [Function.comp_apply] at ht
  rw [hid, hs0, one_mul] at ht
  simpa only [← neg_div, neg_sub] using ht.neg

/-- Actual first-order matched density factor, with its correct negative sign. -/
theorem one_sub_exp_quotient_tendsto {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0 < d) (hsep : Separated D d ξ) (hξ : ξ ∈ D.region) (y : ℂ) :
    Tendsto (fun δ : ℝ => (1 - Real.exp (exponent D ξ δ y)) / δ)
      (𝓝[>] 0) (𝓝 (-((fderiv ℝ (regularLift D ξ) ξ) y))) :=
  exponential_quotient_limit (exponent_tendsto_zero hd hsep hξ y)
    (exponent_quotient_tendsto hd hsep hξ y)

end PDELibNextR55.ProjectedTaylor
