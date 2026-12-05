module

public import PDELib.Elliptic.Regularity.MassiveInverse
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Two-derivative gain for the whole-space massive Laplacian in the L² scale

Uses Mathlib's actual `MemSobolev` and distributional Laplacian.
The H² estimate concerns an L² representative of the Bessel potential.
All results concern mass one, complex-valued distributions and exponent two.

Extracted from the author's `Regularity213233.lean`; source hashes and
exact extraction records are recorded in the v2 provenance manifest.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap Real Laplacian

namespace PDELib.Elliptic.Regularity

open TemperedDistribution
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Correction for the Fourier convention used by mathlib. -/
noncomputable def besselMassRatio (x : E) : ℂ :=
  ((1 + ‖x‖ ^ 2 : ℝ) : ℂ) * inverseMassSymbol x

theorem besselMassRatio_growth : (besselMassRatio (E := E)).HasTemperateGrowth := by
  have hnorm : (fun x : E => 1 + ‖x‖ ^ 2).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).add (Function.hasTemperateGrowth_norm_sq E)
  exact (Complex.ofRealCLM.hasTemperateGrowth.comp hnorm).mul inverseMassSymbol_growth

theorem besselMassRatio_bound (x : E) : ‖besselMassRatio x‖ ≤ 1 := by
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have hx : ‖x‖ ≤ ‖(2 * Real.pi) • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hπ]
    nlinarith [Real.pi_gt_three, norm_nonneg x]
  have hx2 : ‖x‖ ^ 2 ≤ ‖(2 * Real.pi) • x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hx 2
  simp only [besselMassRatio, inverseMassSymbol, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Real.rpow_neg_one, abs_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖ ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ (1 + ‖(2 * Real.pi) • x‖ ^ 2)⁻¹)]
  exact (mul_inv_le_iff₀ (by positivity)).mpr (by linarith)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem besselPotential_two_massiveInverse (f : 𝓢'(E, ℂ)) :
    besselPotential E ℂ 2 (massiveInverse f) =
      fourierMultiplierCLM ℂ besselMassRatio f := by
  rw [besselPotential, massiveInverse,
    fourierMultiplierCLM_fourierMultiplierCLM_apply inverseMassSymbol_growth (by fun_prop)]
  apply congrArg (fun g : E → ℂ => fourierMultiplierCLM ℂ g f)
  ext x
  simp [besselMassRatio, mul_comm]

/-- The inverse of the ACTUAL operator 1 - Laplacian gains two derivatives
in the standard H^s scale, for every real Sobolev order s. -/
theorem massiveInverse_memSobolev {s : ℝ} {f : 𝓢'(E, ℂ)}
    (hf : MemSobolev s 2 f) : MemSobolev (s + 2) 2 (massiveInverse f) := by
  have hr : MemSobolev s 2 (fourierMultiplierCLM ℂ besselMassRatio f) :=
    hf.fourierMultiplierCLM_of_bounded besselMassRatio_growth ⟨1, besselMassRatio_bound⟩
  rw [← besselPotential_two_massiveInverse] at hr
  simpa only [add_comm 2 s] using memSobolev_besselPotential_iff.mp hr

/-- Distributional solutions inherit two Sobolev derivatives from the source.
No Sobolev membership of the unknown solution is assumed. -/
theorem massive_distribution_regularity {s : ℝ} {f : 𝓢'(E, ℂ)}
    (hf : MemSobolev s 2 f) (u : 𝓢'(E, ℂ)) (hu : u - Δ u = f) :
    MemSobolev (s + 2) 2 u := by
  have hsolution : massiveInverse f = u := by
    rw [← massiveOperator_eq] at hu
    simpa only [massiveInverse_operator] using (congrArg massiveInverse hu).symm
  rw [← hsolution]
  exact massiveInverse_memSobolev hf

/-- In particular, every L2 source has a unique tempered solution, and that
solution is in H2. The Sobolev membership is obtained from the equation. -/
theorem l2_source_unique_h2_solution (f : Lp ℂ 2 (volume : Measure E)) :
    ∃! u : 𝓢'(E, ℂ), u - Δ u = (f : 𝓢'(E, ℂ)) ∧ MemSobolev 2 2 u := by
  have hf : MemSobolev 0 2 (f : 𝓢'(E, ℂ)) := ⟨f, by simp⟩
  obtain ⟨u, hu, huniq⟩ := massive_distribution_unique_solution (f : 𝓢'(E, ℂ))
  refine ⟨u, ⟨hu, ?_⟩, fun v hv => huniq v hv.1⟩
  simpa only [zero_add] using massive_distribution_regularity hf u hu

theorem l2_distributional_solution_memH2
    (f : Lp ℂ 2 (volume : Measure E)) (u : 𝓢'(E, ℂ))
    (hu : u - Δ u = (f : 𝓢'(E, ℂ))) : MemSobolev 2 2 u := by
  have hf : MemSobolev 0 2 (f : 𝓢'(E, ℂ)) := ⟨f, by simp⟩
  simpa only [zero_add] using massive_distribution_regularity hf u hu

/-- Quantitative L2 multiplier estimate, with an actual L2 representative. -/
theorem bounded_multiplier_L2_rep (g : E → ℂ)
    (hg : g.HasTemperateGrowth) (hbound : ∀ x, ‖g x‖ ≤ 1)
    (f : Lp ℂ 2 (volume : Measure E)) :
    ∃ v : Lp ℂ 2 (volume : Measure E),
      fourierMultiplierCLM ℂ g (f : 𝓢'(E, ℂ)) = (v : 𝓢'(E, ℂ)) ∧ ‖v‖ ≤ ‖f‖ := by
  have hgm : MemLp g ⊤ (volume : Measure E) :=
    memLp_top_of_bound hg.1.continuous.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hbound)
  let F : Lp ℂ 2 (volume : Measure E) := (hgm.toLp g) • (𝓕 f)
  refine ⟨𝓕⁻ F, ?_, ?_⟩
  · rw [fourierMultiplierCLM_apply, Lp.fourier_toTemperedDistribution_eq,
      ← Lp.toTemperedDistribution_smul_eq (p := ⊤) (q := 2) (r := 2) hg hgm (𝓕 f),
      Lp.fourierInv_toTemperedDistribution_eq]
  · have hF : ‖F‖ ≤ ‖𝓕 f‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (hgm.toLp g) (𝓕 f),
        hgm.coeFn_toLp] with x hx hxg
      change ‖((hgm.toLp g) • (𝓕 f) : Lp ℂ 2 (volume : Measure E)) x‖ ≤ ‖(𝓕 f) x‖
      rw [hx]
      change ‖(hgm.toLp g) x • (𝓕 f) x‖ ≤ ‖(𝓕 f) x‖
      rw [hxg, norm_smul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
    calc
      ‖𝓕⁻ F‖ = ‖F‖ := (Lp.fourierTransformₗᵢ E ℂ).symm.norm_map F
      _ ≤ ‖𝓕 f‖ := hF
      _ = ‖f‖ := Lp.norm_fourier_eq f

/-- An explicit H2 estimate in mathlib's Bessel normalization. -/
theorem l2_source_h2_estimate (f : Lp ℂ 2 (volume : Measure E))
    (u : 𝓢'(E, ℂ)) (hu : u - Δ u = (f : 𝓢'(E, ℂ))) :
    ∃ v : Lp ℂ 2 (volume : Measure E),
      besselPotential E ℂ 2 u = (v : 𝓢'(E, ℂ)) ∧ ‖v‖ ≤ ‖f‖ := by
  have hsolution : massiveInverse (f : 𝓢'(E, ℂ)) = u := by
    rw [← massiveOperator_eq] at hu
    simpa only [massiveInverse_operator] using (congrArg massiveInverse hu).symm
  rw [← hsolution, besselPotential_two_massiveInverse]
  exact bounded_multiplier_L2_rep besselMassRatio besselMassRatio_growth besselMassRatio_bound f

end PDELib.Elliptic.Regularity
