import PDELibNextR34.Bubble.WeakRescaling
import PDELibNextR33.Bubble.JacobiMoments

/-!
# Preservation of the original physical Jacobi moments under blow-up

Original private PDELib R34 proofs by OpenAI Codex (contributor rescale_r34).
The actual annular cutoff weight carries inverse-square scale, which cancels
the planar Lebesgue Jacobian exactly. The three inherited physical moments,
including their evaluated Gram normalizations, are preserved at moving centres.
Mathlib and inherited PDELib authors and notices are retained. These results
assert coordinate transport, not a concentration-uniform complement estimate.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set MeasureTheory Metric
namespace PDELibNextR34.MomentRescaling
open WeakRescaling
open PDELibNextR28.BubbleMomentModes
open PDELibNextR10.PhysicalOrthogonality (cutoffWeight logRadius)
open PDELibNextR33.JacobiMoments (amplitude combination)

/-- Exact inverse-square scaling of the actual logarithmic annular cutoff,
including its value at the centre. -/
theorem cutoffWeight_scaling {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    cutoffWeight δ z = δ⁻¹^2 * cutoffWeight 1 (δ⁻¹ • z) := by
  have hn : ‖δ⁻¹ • z‖ = δ⁻¹ * ‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ)]
  have hr : logRadius 1 ‖δ⁻¹ • z‖ = logRadius δ ‖z‖ := by
    unfold logRadius
    rw [hn,div_one,div_eq_mul_inv,mul_comm]
  unfold cutoffWeight
  rw [hr,hn,mul_pow]
  by_cases hz : z = 0
  · simp [hz]
  · have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    field_simp

/-- The actual weighted Jacobi tests have the inverse-square scale required
by two-dimensional physical area integration. -/
theorem weight_scaling {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) (i : Fin 3) (x : ℂ) :
    weight δ ξ i x = δ⁻¹^2 * weight 1 0 i (δ⁻¹ • (x-ξ)) := by
  rw [weight,cutoffWeight_scaling hδ,
    PDELibNextR29.SmoothBubbleParameters.jacobi_scaling hδ]
  simp only [weight,sub_zero]
  ring

/-- The three genuine uncut Jacobi modes become the corresponding unit modes. -/
theorem jacobi_blowup {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) (i : Fin 3) :
    blowup δ ξ (jacobi δ ξ i) = jacobi 1 0 i := by
  funext y
  simp only [blowup,PDELibNextR29.SmoothBubbleParameters.jacobi_scaling hδ,
    inverse_affine hδ]

theorem combination_blowup {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) (a : Fin 3 → ℝ) :
    blowup δ ξ (combination δ ξ a) = combination 1 0 a := by
  funext y
  simp only [blowup,combination,
    PDELibNextR29.SmoothBubbleParameters.jacobi_scaling hδ,inverse_affine hδ]

/-- An actual physical area moment is unchanged by positive scale and moving
centre. The original weight and its inverse-square factor are used verbatim. -/
theorem integral_weight_blowup {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (i : Fin 3) (u : ℂ → ℝ) :
    (∫ x, weight δ ξ i x * u x) = ∫ y, weight 1 0 i y * blowup δ ξ u y := by
  calc
    _ = ∫ x, δ⁻¹^2 * (weight 1 0 i (δ⁻¹ • (x-ξ)) *
        blowup δ ξ u (δ⁻¹ • (x-ξ))) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [weight_scaling hδ]
      simp only [blowup,affine_inverse hδ]
      ring
    _ = _ := PDELibNextR30.EnergyScaling.integral_rescaled_density hδ ξ
      (fun y => weight 1 0 i y * blowup δ ξ u y)

/-- Continuous physical states give genuinely integrable moments on both sides
of the preceding coordinate identity. -/
theorem moment_pairings_integrable {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (i : Fin 3) {u : ℂ → ℝ} (hu : Continuous u) :
    Integrable (fun x => weight δ ξ i x * u x) ∧
      Integrable (fun y => weight 1 0 i y * blowup δ ξ u y) := by
  constructor
  · exact ((weight_continuous hδ ξ i).mul hu).integrable_of_hasCompactSupport
      (weight_compact hδ ξ i).mul_right
  · exact ((weight_continuous (by norm_num : (0:ℝ)<1) 0 i).mul
      (blowup_continuous hu δ ξ)).integrable_of_hasCompactSupport
      (weight_compact (by norm_num : (0:ℝ)<1) 0 i).mul_right

/-- Normalized physical amplitudes use exactly the same inherited Gram constants. -/
theorem amplitude_blowup {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) (u : ℂ → ℝ) :
    amplitude δ ξ u = amplitude 1 0 (blowup δ ξ u) := by
  funext i
  unfold amplitude
  rw [integral_weight_blowup hδ]

theorem zero_moments_blowup_iff {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) (u : ℂ → ℝ) :
    (∀ i : Fin 3, (∫ x, weight δ ξ i x * u x) = 0) ↔
      ∀ i : Fin 3, (∫ y, weight 1 0 i y * blowup δ ξ u y) = 0 := by
  simp only [integral_weight_blowup hδ]

/-- The original bounded-domain moment functional equals the unit-coordinate
amplitude of any actual extension of the original continuous state. This ties
blow-up orthogonality to the inherited physical domain complement. -/
theorem domain_moment_blowup (D : PDELibNextR7.MovingProjection.Domain)
    {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1)) ⊆ D.region) (i : Fin 3)
    (u : C(closure D.region,ℝ)) (v : ℂ → ℝ)
    (hv : ∀ x : closure D.region, v x = u x) :
    PDELibNextR28.BubbleMomentDomain.moment D hδ ξ hball i u =
      amplitude 1 0 (blowup δ ξ v) i := by
  rw [PDELibNextR28.BubbleMomentDomain.moment_eq_integral D hδ ξ hball i u v hv,
    integral_weight_blowup hδ]
  simp only [amplitude,div_eq_mul_inv,mul_comm]

end PDELibNextR34.MomentRescaling
