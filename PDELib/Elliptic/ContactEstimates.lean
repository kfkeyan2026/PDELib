module

public import PDELib.External.OpenAI.Analysis.PDE.Elliptic.LocalizedABP
public import PDELib.External.OpenAI.Analysis.PDE.Elliptic.Boundary.GaussianHopf
public import PDELib.External.OpenAI.Analysis.PDE.Elliptic.HarnackSource
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! ABP and weak Harnack estimates for nondivergence-form operators and a
quantitative Hopf boundary inequality from a positive inner boundary value. -/
public section
open Set Filter Metric
open scoped Topology
namespace PDELib.Elliptic.ContactEstimates
open PDELib.External.OpenAI.Analysis.PDE.Elliptic
export PDELib.External.OpenAI.Analysis.PDE.Elliptic (ellipticTrace lowerContactSet
  abp_ellipticTrace_power_bound abp_negative_contact_bound abp_localized_forcing
  ellipticTrace_comparison uniform_weak_harnack_at_level uniform_weak_harnack_bounded_source
  gaussian_hopf_annulus)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- At a zero on the outer sphere the derivative along the inward unit normal
is strictly positive. The comparison giving the required linear growth is
proved from the differential inequality on the annulus. -/
theorem inward_derivative_pos (A : E → E →L[ℝ] E) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {a R r l lam L : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hrR : r < R)
    (hl : 0 < l) (hlam : 0 < lam)
    (hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * r ^ 2)
    (hlo : ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → ∀ w : E, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w))
    (hhi : ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → ∀ w : E, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2)
    (hLu : ∀ x, r ≤ ‖x‖ → ‖x‖ < R → ellipticTrace A u x ≤ 0)
    (hin : ∀ x, ‖x‖ = r → l ≤ u x) (hout : ∀ x, ‖x‖ = R → 0 ≤ u x)
    (v : E) (hv : ‖v‖ = 1) (hz : u ((-R) • v) = 0) :
    0 < fderiv ℝ u ((-R) • v) v := by
  let f (t : ℝ) := u ((t-R) • v)
  have line : HasDerivAt (fun t : ℝ => (t-R) • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).sub_const R).smul_const v
  have hd : HasDerivAt f (fderiv ℝ u ((-R) • v) v) 0 := by
    simpa only [f, Function.comp_def, zero_sub] using (hu.differentiable (by norm_num) ((0-R) • v)).hasFDerivAt.comp_hasDerivAt 0 line
  have hcmp := gaussian_hopf_annulus A hu ha.le hr hrR hl.le (show (0:ℝ) ≤ 0 by rfl)
    hlam hscale hlo hhi (by simpa using hLu) hin hout
  have hg : ∀ᶠ t in 𝓝[>] (0:ℝ), l * a * R * Real.exp (-a * R^2) ≤ slope f 0 t := by
    have ht₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have ht₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, t < R-r :=
      (eventually_lt_nhds (show (0:ℝ) < R-r by linarith)).filter_mono nhdsWithin_le_nhds
    filter_upwards [ht₀, ht₁] with t ht ht'
    have hnorm : ‖(t-R) • v‖ = R-t := by
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring
    have h₁ := hopfBarrier_normal_lower (a := a) (l := l) (R := R) (k := 0)
      ha.le hl.le le_rfl v hv (show 0 ≤ t from le_of_lt ht) (by linarith)
    have h₂ := hcmp ((t-R) • v) (by rw [hnorm]; linarith) (by rw [hnorm]; linarith)
    rw [slope_def_field, sub_zero, show f 0 = 0 by simpa [f] using hz, sub_zero]
    apply (le_div_iff₀ ht).mpr
    simpa using h₁.trans h₂
  have hpos : 0 < l * a * R * Real.exp (-a * R^2) := by
    have : 0 < R := lt_of_le_of_lt hr hrR
    positivity
  exact hpos.trans_le (ge_of_tendsto ((hasDerivAt_iff_tendsto_slope_left_right.mp hd).2) hg)
end PDELib.Elliptic.ContactEstimates
