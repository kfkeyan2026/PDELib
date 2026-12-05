import PDELibNextR53.Bubble.GrowingCutoff
import PDELibNextR34.Bubble.WeakRescaling

/-!
# Scaling and pointwise limits of the original wider Jacobi tests

Original private PDELib R55 proofs by OpenAI Codex (contributor cutoff_r55).
The functions are precisely the R36 MixedGram tests, not the narrower basis.
The actual logarithmic cutoff becomes a unit-scale cutoff; its true growing
width makes it converge pointwise to one. The final integral identity keeps
the planar Jacobian and the normalization by scale explicit.
Uses the accepted PDELib R29/R30/R31/R34/R36/R53 scaling and cutoff results,
and Mathlib's smoothTransition, continuity, and Bochner integral APIs.
Inherited Mathlib, PDELib and DifferentialGeometry authors and license notices
are retained. Personal research use only; no publication or external transfer.
These results alone do not identify any bare-defect moment or reduced zero.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PDELibNextR55.TestScaling
open PDELibNextR31 PDELibNextR36 PDELibNextR53
open PDELibNextR28.BubbleMomentModes (jacobi)

/-- The same logarithmic cutoff in the original unit-scale wider test. -/
def unitCutoff (T : ℝ) (y : ℂ) : ℝ :=
  LogCutoff.cutoff (2 * Real.exp 1) T 0 y

theorem unitCutoff_nonneg (T : ℝ) (y : ℂ) : 0 ≤ unitCutoff T y :=
  LogCutoff.cutoff_nonneg _ _ _ _

theorem unitCutoff_le_one (T : ℝ) (y : ℂ) : unitCutoff T y ≤ 1 :=
  LogCutoff.cutoff_le_one _ _ _ _

/-- Exact affine scaling of the original logarithmic radial expression,
including the centre and without a positivity restriction on width. -/
theorem cutoff_affine {δ : ℝ} (hδ : 0 < δ) (T : ℝ) (ξ y : ℂ) :
    LogCutoff.cutoff (2 * (δ * Real.exp 1)) T ξ (ξ + δ • y) =
      unitCutoff T y := by
  unfold unitCutoff LogCutoff.cutoff LogCutoff.argument
  simp only [add_sub_cancel_left, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos hδ]
  congr 3
  field_simp

/-- Exact scaling of the wider Jacobi test used in the actual mixed matrix. -/
theorem test_affine {δ : ℝ} (hδ : 0 < δ) (T : ℝ) (ξ y : ℂ) (i : Fin 3) :
    MixedGram.test δ T ξ i (ξ + δ • y) =
      unitCutoff T y * jacobi 1 0 i y := by
  rw [MixedGram.test, cutoff_affine hδ,
    PDELibNextR29.SmoothBubbleParameters.jacobi_scaling hδ]
  simp [hδ.ne']

/-- The true transition argument tends to one as its logarithmic width grows.
This statement includes y = 0 because the original cutoff defines that point. -/
theorem unitCutoff_tendsto_atTop (y : ℂ) :
    Tendsto (fun T : ℝ => unitCutoff T y) atTop (𝓝 1) := by
  have h : Tendsto (fun T : ℝ =>
      1 - Real.log (‖y‖ ^ 2 / (2 * Real.exp 1) ^ 2) / (2 * T))
      atTop (𝓝 1) := by
    have hi := (tendsto_inv_atTop_zero :
      Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0))
    have he := hi.const_mul
      (Real.log (‖y‖ ^ 2 / (2 * Real.exp 1) ^ 2) / 2)
    have he' := he.const_sub 1
    convert he' using 1
    · ext T
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · norm_num
  simpa only [unitCutoff, LogCutoff.cutoff, LogCutoff.argument, sub_zero,
    Real.smoothTransition.one, Function.comp_def] using
    Real.smoothTransition.continuousAt.tendsto.comp h

theorem growing_cutoff_tendsto_one {r : ℝ} (hr : 0 < r) (y : ℂ) :
    Tendsto (fun δ : ℝ => unitCutoff (GrowingCutoff.width r δ) y)
      (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  (unitCutoff_tendsto_atTop y).comp (GrowingCutoff.width_tendsto_atTop hr)

/-- Moving physical centres require no extra convergence assumption here:
the genuine affine scaling removes them from the original test exactly. -/
theorem growing_test_tendsto_jacobi {r : ℝ} (hr : 0 < r)
    (ξ : ℝ → ℂ) (y : ℂ) (i : Fin 3) :
    Tendsto (fun δ : ℝ => MixedGram.test δ (GrowingCutoff.width r δ)
      (ξ δ) i (ξ δ + δ • y)) (𝓝[>] (0 : ℝ)) (𝓝 (jacobi 1 0 i y)) := by
  have h := (growing_cutoff_tendsto_one hr y).mul_const (jacobi 1 0 i y)
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (test_affine hδ (GrowingCutoff.width r δ) (ξ δ) y i).symm

/-- Exact normalization of the physical source pairing. The area Jacobian
δ² and the outer division by δ leave precisely the single factor δ. -/
theorem normalized_integral_test_affine {δ : ℝ} (hδ : 0 < δ)
    (T : ℝ) (ξ : ℂ) (i : Fin 3) (f : ℂ → ℝ) :
    (∫ z, f z * MixedGram.test δ T ξ i z) / δ =
      ∫ y, δ * f (ξ + δ • y) * (unitCutoff T y * jacobi 1 0 i y) := by
  rw [PDELibNextR34.WeakRescaling.integral_blowup hδ ξ, ← integral_div]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [PDELibNextR34.WeakRescaling.blowup,
    PDELibNextR34.WeakRescaling.affine, test_affine hδ]
  field_simp

end PDELibNextR55.TestScaling
