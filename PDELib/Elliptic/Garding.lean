module

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.Coefficient

/-! # Gårding's inequality for a divergence-form energy with lower-order terms

The measure can be restricted to the domain. The gradient and value arguments
are separate, so the same result applies to any Sobolev representation in L².

用主部椭圆性和低阶项界给出 Gårding 型能量下界。
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter InnerProductSpace
open PDELib.External.OpenAI.Analysis.PDE.Weak

namespace PDELib.Elliptic

/-- For an elliptic principal part, bounded drift `b` and potential `c ≥ -Q`,
the lower-order terms can be absorbed at the cost of an explicit L² shift.
The vectors `g` and scalars `u` represent a weak gradient and a value. -/
theorem garding_energy_lower_bound {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {μ : Measure X}
    (A : X → V →L[ℝ] V) (b : X → V →L[ℝ] ℝ) (c : X → ℝ →L[ℝ] ℝ)
    (hA : AEStronglyMeasurable A μ) (hb : AEStronglyMeasurable b μ)
    (hc : AEStronglyMeasurable c μ) {lam Λ B D Q : ℝ} (hlam : 0 < lam)
    (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ Λ) (hbM : ∀ᵐ x ∂μ, ‖b x‖ ≤ B)
    (hcM : ∀ᵐ x ∂μ, ‖c x‖ ≤ D)
    (hell : ∀ᵐ x ∂μ, ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v)
    (hpot : ∀ᵐ x ∂μ, ∀ s, -Q * ‖s‖ ^ 2 ≤ inner ℝ (c x s) s)
    (g : Lp V 2 μ) (u : Lp ℝ 2 μ) :
    (lam / 2) * ‖g‖ ^ 2 ≤
      inner ℝ (fieldMultiplierCLM A hA hAM g) g +
      inner ℝ (fieldMultiplierCLM b hb hbM g) u +
      inner ℝ (fieldMultiplierCLM c hc hcM u) u +
      (Q + B ^ 2 / (2 * lam)) * ‖u‖ ^ 2 := by
  let bG := fieldMultiplierCLM b hb hbM g
  have hprincipal := fieldMultiplier_lower_bound A hA hAM hell g
  have hpotential := fieldMultiplier_lower_bound c hc hcM hpot u
  have hbn : ‖bG‖ ≤ B * ‖g‖ := norm_fieldMultiplier_le b hb hbM g
  have hcross : -(B * ‖g‖ * ‖u‖) ≤ inner ℝ bG u :=
    ((neg_le_neg ((abs_real_inner_le_norm bG u).trans
      (mul_le_mul_of_nonneg_right hbn (norm_nonneg u))))).trans (neg_abs_le _)
  have hy : B * ‖g‖ * ‖u‖ ≤ lam / 2 * ‖g‖ ^ 2 + (B ^ 2 / (2 * lam)) * ‖u‖ ^ 2 := by
    apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * lam by positivity)).mp
    field_simp
    nlinarith [sq_nonneg (lam * ‖g‖ - B * ‖u‖)]
  change _ ≤ _ + inner ℝ bG u + _ + _
  linarith only [hprincipal, hpotential, hcross, hy]

end PDELib.Elliptic
