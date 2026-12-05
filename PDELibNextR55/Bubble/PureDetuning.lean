import PDELibNextR55.Bubble.TestScaling
import PDELibNextR55.Bubble.BubbleMoments
import PDELibNextR38.Bubble.DetunedEstimates
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Vanishing of the actual pure detuning mode contribution

Original private PDELib R55 proofs by OpenAI Codex (contributor cutoff_r55).
The unit integrals contain the original wider cutoff, original Jacobi modes,
and original bubble coefficient. Actual integrability and zero whole-plane
moments from BubbleMoments imply the cutoff integrals tend to zero by dominated
convergence. An O(scale) physical detuning has a bounded normalized exponential
difference; no convergence of detuning/scale is assumed or asserted.
Uses accepted PDELib R38 exponential estimates and Mathlib dominated convergence.
Retain inherited PDELib, Mathlib and DifferentialGeometry authors and licenses.
Personal research use only; no publication or external transmission.
This first-order cancellation does not close the scale equation or find zeros.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PDELibNextR55.PureDetuning
open PDELibNextR28.EnergyJacobi (coefficient coefficient_continuous)
open PDELibNextR28.BubbleMomentModes (jacobi)
open PDELibNextR55.TestScaling

/-- The actual bubble moment with the same wider cutoff as the physical test. -/
def unitMoment (T : ℝ) (i : Fin 3) : ℝ :=
  ∫ y : ℂ, coefficient 1 0 y * unitCutoff T y * jacobi 1 0 i y

theorem integrand_bound (T : ℝ) (i : Fin 3) (y : ℂ) :
    ‖coefficient 1 0 y * unitCutoff T y * jacobi 1 0 i y‖ ≤
      ‖coefficient 1 0 y * jacobi 1 0 i y‖ := by
  have hc : |unitCutoff T y| ≤ 1 := by
    rw [abs_of_nonneg (unitCutoff_nonneg T y)]
    exact unitCutoff_le_one T y
  calc
    _ = |coefficient 1 0 y * jacobi 1 0 i y| * |unitCutoff T y| := by
      simp only [Real.norm_eq_abs, abs_mul]
      ring
    _ ≤ |coefficient 1 0 y * jacobi 1 0 i y| * 1 :=
      mul_le_mul_of_nonneg_left hc (abs_nonneg _)
    _ = _ := by simp only [mul_one, Real.norm_eq_abs]

theorem integrand_continuous {T : ℝ} (hT : 0 < T) (i : Fin 3) :
    Continuous (fun y : ℂ =>
      coefficient 1 0 y * unitCutoff T y * jacobi 1 0 i y) :=
  (((coefficient_continuous (by norm_num : (0 : ℝ) < 1) 0).mul
    (PDELibNextR31.LogCutoff.cutoff_smooth (by positivity) hT 0 0).continuous).mul
    (PDELibNextR29.SmoothBubbleBasis.jacobi_smooth
      (by norm_num : (0 : ℝ) < 1) 0 i 0).continuous)

theorem unitMoment_integrable {T : ℝ} (hT : 0 < T) (i : Fin 3) :
    Integrable (fun y : ℂ =>
      coefficient 1 0 y * unitCutoff T y * jacobi 1 0 i y) :=
  (BubbleMoments.mode_integrable i).norm.mono'
    (integrand_continuous hT i).aestronglyMeasurable
    (Filter.Eventually.of_forall (integrand_bound T i))

/-- Dominated convergence uses proved actual mode moments, not supplied zeros. -/
theorem unitMoment_tendsto_zero (i : Fin 3) :
    Tendsto (fun T : ℝ => unitMoment T i) atTop (𝓝 0) := by
  have H : Tendsto (fun T : ℝ => unitMoment T i) atTop
      (𝓝 (∫ y : ℂ, coefficient 1 0 y * jacobi 1 0 i y)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun y : ℂ => ‖coefficient 1 0 y * jacobi 1 0 i y‖)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact (integrand_continuous hT i).aestronglyMeasurable
    · filter_upwards [] with T
      exact Filter.Eventually.of_forall (integrand_bound T i)
    · exact (BubbleMoments.mode_integrable i).norm
    · filter_upwards [] with y
      simpa only [mul_one] using
        ((unitCutoff_tendsto_atTop y).const_mul (coefficient 1 0 y)).mul_const
          (jacobi 1 0 i y)
  simpa only [BubbleMoments.mode_integral] using H

theorem growing_unitMoment_tendsto_zero {r : ℝ} (hr : 0 < r) (i : Fin 3) :
    Tendsto (fun δ : ℝ => unitMoment (PDELibNextR53.GrowingCutoff.width r δ) i)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (unitMoment_tendsto_zero i).comp
    (PDELibNextR53.GrowingCutoff.width_tendsto_atTop hr)

/-- An actual O(scale) detuning tends to zero along arbitrary positive scales. -/
theorem detuning_tendsto_zero {α : Type*} {l : Filter α} {M : ℝ}
    (δ σ : α → ℝ) (hδ : Tendsto δ l (𝓝[>] (0 : ℝ)))
    (hσ : ∀ᶠ x in l, |σ x| ≤ M * δ x) : Tendsto σ l (𝓝 0) := by
  have H : Tendsto (fun x => M * δ x) l (𝓝 0) := by
    simpa only [mul_zero] using
      (hδ.mono_right nhdsWithin_le_nhds).const_mul M
  apply squeeze_zero_norm' _ H
  simpa only [Real.norm_eq_abs] using hσ

theorem exp_detuning_tendsto_one {α : Type*} {l : Filter α} {M : ℝ}
    (δ σ : α → ℝ) (hδ : Tendsto δ l (𝓝[>] (0 : ℝ)))
    (hσ : ∀ᶠ x in l, |σ x| ≤ M * δ x) :
    Tendsto (fun x => Real.exp (σ x)) l (𝓝 1) := by
  simpa only [Real.exp_zero, Function.comp_def] using
    (Real.continuous_exp.continuousAt.tendsto.comp (detuning_tendsto_zero δ σ hδ hσ))

theorem normalized_exp_bound {δ σ M : ℝ} (hδ : 0 < δ)
    (hMδ : M * δ ≤ 1) (hσ : |σ| ≤ M * δ) :
    |(1 - Real.exp σ) / δ| ≤ Real.exp 1 * M := by
  rw [abs_div, abs_sub_comm, abs_of_pos hδ]
  exact (div_le_iff₀ hδ).mpr (PDELibNextR38.DetunedEstimates.exp_sub_one_bound hMδ hσ)

theorem eventually_normalized_exp_bound {α : Type*} {l : Filter α} {M : ℝ}
    (δ σ : α → ℝ) (hδ : Tendsto δ l (𝓝[>] (0 : ℝ)))
    (hσ : ∀ᶠ x in l, |σ x| ≤ M * δ x) :
    ∀ᶠ x in l, |(1 - Real.exp (σ x)) / δ x| ≤ Real.exp 1 * M := by
  have Hp : ∀ᶠ x in l, 0 < δ x := hδ.eventually self_mem_nhdsWithin
  have H : Tendsto (fun x => M * δ x) l (𝓝 0) := by
    simpa only [mul_zero] using
      (hδ.mono_right nhdsWithin_le_nhds).const_mul M
  have Hs : ∀ᶠ x in l, M * δ x < 1 := H.eventually (eventually_lt_nhds (by norm_num))
  filter_upwards [Hp, Hs, hσ] with x hx hs hσx
  exact normalized_exp_bound hx hs.le hσx

/-- No limit of σ/δ is required. Its bounded exponential quotient multiplies
the actual vanishing wider-cutoff mode integral. -/
theorem normalized_pure_detuning_tendsto_zero {α : Type*} {l : Filter α}
    {r M : ℝ} (hr : 0 < r) (δ σ : α → ℝ) (i : Fin 3)
    (hδ : Tendsto δ l (𝓝[>] (0 : ℝ)))
    (hσ : ∀ᶠ x in l, |σ x| ≤ M * δ x) :
    Tendsto (fun x => ((1 - Real.exp (σ x)) / δ x) *
      unitMoment (PDELibNextR53.GrowingCutoff.width r (δ x)) i) l (𝓝 0) := by
  have hm := (growing_unitMoment_tendsto_zero hr i).comp hδ
  have Hb : Tendsto (fun x => (Real.exp 1 * M) *
      |unitMoment (PDELibNextR53.GrowingCutoff.width r (δ x)) i|) l (𝓝 0) := by
    simpa only [abs_zero, mul_zero, Function.comp_def] using hm.abs.const_mul (Real.exp 1 * M)
  apply squeeze_zero_norm' _ Hb
  filter_upwards [eventually_normalized_exp_bound δ σ hδ hσ] with x hx
  simpa only [Real.norm_eq_abs, abs_mul] using
    mul_le_mul_of_nonneg_right hx
      (abs_nonneg (unitMoment (PDELibNextR53.GrowingCutoff.width r (δ x)) i))

end PDELibNextR55.PureDetuning
