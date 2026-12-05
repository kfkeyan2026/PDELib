module

public import Mathlib.Analysis.Distribution.FourierMultiplier

/-!
# The actual massive Laplacian on the whole Euclidean space

Constructs the inverse of `1 - Δ` on complex-valued tempered distributions.
The Fourier symbol includes Mathlib's `2 * π` normalization.
The domain is any finite-dimensional real inner product space with its Borel structure.

Extracted from the author's `Regularity213233.lean`; source hashes and
exact extraction records are recorded in the v2 provenance manifest.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap Real Laplacian

namespace PDELib.Elliptic.Regularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def massSymbol (x : E) : ℂ :=
  ((1 + ‖(2 * Real.pi) • x‖ ^ 2 : ℝ) : ℂ)

noncomputable def inverseMassSymbol (x : E) : ℂ :=
  (((1 + ‖(2 * Real.pi) • x‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ)

theorem massSymbol_growth : (massSymbol (E := E)).HasTemperateGrowth := by
  have hn : (fun x : E => ‖(2 * Real.pi) • x‖ ^ 2).HasTemperateGrowth :=
    (Function.hasTemperateGrowth_norm_sq E).comp (by fun_prop)
  have h1 : (fun _ : E => (1 : ℝ)).HasTemperateGrowth := by fun_prop
  exact Complex.ofRealCLM.hasTemperateGrowth.comp (h1.add hn)

theorem inverseMassSymbol_growth : (inverseMassSymbol (E := E)).HasTemperateGrowth := by
  have h : (fun x : E => (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth := by fun_prop
  have hc : (fun x : E => (2 * Real.pi) • x).HasTemperateGrowth := by fun_prop
  exact Complex.ofRealCLM.hasTemperateGrowth.comp (h.comp hc)

theorem massSymbol_mul_inverse : massSymbol (E := E) * inverseMassSymbol = 1 := by
  ext x
  simp only [massSymbol, inverseMassSymbol, Pi.mul_apply, Pi.one_apply,
    Real.rpow_neg_one, ← Complex.ofReal_mul]
  norm_cast
  exact mul_inv_cancel₀ (ne_of_gt (by positivity))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def massiveOperator : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) :=
  TemperedDistribution.fourierMultiplierCLM ℂ massSymbol

noncomputable def massiveInverse : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) :=
  TemperedDistribution.fourierMultiplierCLM ℂ inverseMassSymbol

theorem massiveOperator_inverse (u : 𝓢'(E, ℂ)) :
    massiveOperator (massiveInverse u) = u := by
  rw [massiveOperator, massiveInverse,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      inverseMassSymbol_growth massSymbol_growth,
    mul_comm, massSymbol_mul_inverse]
  change (TemperedDistribution.fourierMultiplierCLM ℂ (fun _ : E => (1 : ℂ))) u = u
  simp

theorem massiveInverse_operator (u : 𝓢'(E, ℂ)) :
    massiveInverse (massiveOperator u) = u := by
  rw [massiveOperator, massiveInverse,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      massSymbol_growth inverseMassSymbol_growth,
    massSymbol_mul_inverse]
  change (TemperedDistribution.fourierMultiplierCLM ℂ (fun _ : E => (1 : ℂ))) u = u
  simp

theorem fourierMultiplier_add (g h : E → ℂ)
    (hg : g.HasTemperateGrowth) (hh : h.HasTemperateGrowth) :
    TemperedDistribution.fourierMultiplierCLM ℂ (g + h) =
      TemperedDistribution.fourierMultiplierCLM ℂ g +
        TemperedDistribution.fourierMultiplierCLM ℂ h := by
  ext1 u
  simp only [TemperedDistribution.fourierMultiplierCLM_apply,
    TemperedDistribution.smulLeftCLM_add hg hh, add_apply, fourierInv_add]

theorem massiveOperator_eq (u : 𝓢'(E, ℂ)) : massiveOperator u = u - Δ u := by
  have hn : (fun x : E => Complex.ofReal (‖x‖ ^ 2)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (Function.hasTemperateGrowth_norm_sq E)
  have hs : massSymbol (E := E) =
      (fun _ => (1 : ℂ)) + ((2 * Real.pi : ℝ) ^ 2 : ℂ) •
        (fun x : E => Complex.ofReal (‖x‖ ^ 2)) := by
    ext x
    simp [massSymbol, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
      mul_pow, Complex.ofReal_add, Complex.ofReal_mul]
  have hc : ((((2 * Real.pi : ℝ) ^ 2 : ℂ)) •
      (fun x : E => Complex.ofReal (‖x‖ ^ 2))).HasTemperateGrowth := by
    change (fun x : E => (((2 * Real.pi : ℝ) ^ 2 : ℂ)) •
      Complex.ofReal (‖x‖ ^ 2)).HasTemperateGrowth
    have hconst : (fun _ : E => (((2 * Real.pi : ℝ) ^ 2 : ℂ))).HasTemperateGrowth :=
      Function.HasTemperateGrowth.const _
    exact hconst.smul hn
  rw [massiveOperator, hs, fourierMultiplier_add _ _ (by fun_prop) hc,
    TemperedDistribution.fourierMultiplierCLM_const,
    TemperedDistribution.fourierMultiplierCLM_smul hn]
  rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, one_smul]
  simp only [neg_smul, sub_neg_eq_add, ← Complex.coe_smul, Complex.ofReal_pow]

/-- Exact distributional existence and uniqueness for (-Δ+1)u=f. -/
theorem massive_distribution_unique_solution (f : 𝓢'(E, ℂ)) :
    ∃! u : 𝓢'(E, ℂ), u - Δ u = f := by
  refine ⟨massiveInverse f, ?_, ?_⟩
  · change massiveInverse f - Δ (massiveInverse f) = f
    rw [← massiveOperator_eq, massiveOperator_inverse]
  · intro u hu
    rw [← massiveOperator_eq] at hu
    simpa only [massiveInverse_operator] using congrArg massiveInverse hu

end PDELib.Elliptic.Regularity
