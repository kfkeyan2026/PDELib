import PDELibNextR31.Bubble.ExpandedCutoff
import PDELibNextR31.Bubble.JacobiDecay
import PDELibNextR31.Bubble.ExpandedEnergyCutoff
import PDELibNextR30.Bubble.EnergyLocalizationBasic

/-!
# True Jacobi energy separates the scale and translation cutoff errors

Original private PDELib R31 proofs by OpenAI Codex (contributor energy_r31).
The uncut fields satisfy the actual Jacobi PDE. Integration by parts therefore
identifies their cutoff Jacobi energy with the real cutoff-gradient error.
Translation energy decreases with the independent cutoff radius; dilation
energy has a strictly positive uniform lower bound. Increasing a cutoff of
fixed outer/inner ratio cannot make all three modes' energy errors small.
No complement coercivity or uniform inverse is inferred from these estimates.
Preserve inherited Mathlib, PDELib and DifferentialGeometry authors/notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric MeasureTheory InnerProductSpace Filter
open scoped Topology
namespace PDELibNextR31.ExpandedEnergy
open ExpandedCutoff
open PDELibNextR28.BubbleMomentModes (jacobi)
open PDELibNextR28.EnergyJacobi (coefficient)
open PDELibNextR28.EnergyLocal (energyDensity energyDensity_nonneg)
open ExpandedEnergyCutoff (unitEnergy unitEnergy_pos)

/-- The actual potential-subtracted energy, not a prescribed quadratic form. -/
def jacobiEnergy {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) : ℝ :=
  (∫ z, energyDensity (basis hδ hR ξ i) z)-
    ∫ z, coefficient δ ξ z*(basis hδ hR ξ i z)^2

/-- Exact localization follows from the true homogeneous Jacobi equation. -/
theorem energy_eq_cutoff {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) :
    jacobiEnergy hδ hR ξ i=∫ z, (jacobi δ ξ i z)^2*energyDensity (cutoff hδ hR ξ) z := by
  exact PDELibNextR30.EnergyLocalizationBasic.jacobi_cutoff_energy
    (PDELibNextR29.SmoothBubbleBasis.jacobi_smooth hδ ξ i 2)
    (PDELibNextR30.JacobiDefectModes.jacobi_equation hδ ξ i)
    (cutoff hδ hR ξ).contDiff (cutoff hδ hR ξ).hasCompactSupport

theorem energy_nonneg {δ R : ℝ} (hδ : 0<δ) (hR : 0<R) (ξ : ℂ) (i : Fin 3) :
    0≤jacobiEnergy hδ hR ξ i := by
  rw [energy_eq_cutoff]
  exact integral_nonneg (fun z => mul_nonneg (sq_nonneg _) (energyDensity_nonneg _ z))

/-- When its derivative is nonzero, the enlarged cutoff lies outside Rδ. -/
theorem radius_le_of_density_ne_zero {δ R : ℝ} (hδ : 0<δ) (hR : 0<R)
    (ξ : ℂ) {z : ℂ} (hz : energyDensity (cutoff hδ hR ξ) z≠0) : R*δ≤‖z-ξ‖ := by
  have hr := ExpandedEnergyCutoff.inner_le_of_density_ne_zero (mul_pos hR hδ) ξ hz
  have he : (1:ℝ)≤Real.exp 1 := Real.one_le_exp (by norm_num)
  have hre : R*δ≤(R*δ)*Real.exp 1 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he (mul_pos hR hδ).le
  exact hre.trans hr

/-- A single actual cutoff-energy constant controls both translation modes. -/
theorem translation_energy_le {δ R : ℝ} (hδ : 0<δ) (hR : 0<R)
    (ξ : ℂ) (i : Fin 3) (hi : i≠0) : jacobiEnergy hδ hR ξ i≤4*unitEnergy/R^2 := by
  rw [energy_eq_cutoff]
  have hw := ExpandedEnergyCutoff.weighted_integrable (mul_pos hR hδ) ξ
    (PDELibNextR29.SmoothBubbleBasis.jacobi_smooth hδ ξ i 0).continuous
  have hc := PDELibNextR29.CompactEnergy.energy_integrable
    (cutoff hδ hR ξ).contDiff (cutoff hδ hR ξ).hasCompactSupport
  calc
    _ ≤ ∫ z, (2/R)^2*energyDensity (cutoff hδ hR ξ) z := by
      apply integral_mono hw (hc.const_mul ((2/R)^2))
      intro z
      by_cases hz : energyDensity (cutoff hδ hR ξ) z=0
      · dsimp only [ExpandedCutoff.cutoff] at hz ⊢
        simp only [hz,mul_zero,le_refl]
      · have hb := JacobiDecay.translation_abs_le_of_radius hδ hR ξ z i hi
          (radius_le_of_density_ne_zero hδ hR ξ hz)
        have hs : (jacobi δ ξ i z)^2≤(2/R)^2 := by
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hb
        exact mul_le_mul_of_nonneg_right hs (energyDensity_nonneg _ z)
    _ = (2/R)^2*unitEnergy := by
      rw [integral_const_mul]
      congr 1
      exact ExpandedEnergyCutoff.energy_eq_unit (mul_pos hR hδ) ξ
    _ = _ := by ring

/-- The scale mode retains a positive cutoff-energy cost for every R≥2. -/
theorem dilation_energy_ge {δ R : ℝ} (hδ : 0<δ) (hR : 0<R)
    (hR2 : 2≤R) (ξ : ℂ) : unitEnergy/4≤jacobiEnergy hδ hR ξ 0 := by
  rw [energy_eq_cutoff]
  have hw := ExpandedEnergyCutoff.weighted_integrable (mul_pos hR hδ) ξ
    (PDELibNextR29.SmoothBubbleBasis.jacobi_smooth hδ ξ 0 0).continuous
  have hc := PDELibNextR29.CompactEnergy.energy_integrable
    (cutoff hδ hR ξ).contDiff (cutoff hδ hR ξ).hasCompactSupport
  calc
    _ = ∫ z, (1/4:ℝ)*energyDensity (cutoff hδ hR ξ) z := by
      rw [integral_const_mul]
      rw [show (∫ z, energyDensity (cutoff hδ hR ξ) z)=unitEnergy from
        ExpandedEnergyCutoff.energy_eq_unit (mul_pos hR hδ) ξ]
      ring
    _ ≤ _ := by
      apply integral_mono (hc.const_mul (1/4:ℝ)) hw
      intro z
      by_cases hz : energyDensity (cutoff hδ hR ξ) z=0
      · dsimp only [ExpandedCutoff.cutoff] at hz ⊢
        simp only [hz,mul_zero,le_refl]
      · have hr := radius_le_of_density_ne_zero hδ hR ξ hz
        have h2 : 2*δ≤‖z-ξ‖ := (mul_le_mul_of_nonneg_right hR2 hδ.le).trans hr
        exact mul_le_mul_of_nonneg_right (JacobiDecay.dilation_sq_ge_quarter hδ ξ z h2)
          (energyDensity_nonneg _ z)

/-- The lower-bound constant is strictly positive, independent of δ, ξ and R. -/
theorem dilation_energy_pos {δ R : ℝ} (hδ : 0<δ) (hR : 0<R)
    (hR2 : 2≤R) (ξ : ℂ) : 0<jacobiEnergy hδ hR ξ 0 :=
  lt_of_lt_of_le (div_pos unitEnergy_pos (by norm_num)) (dilation_energy_ge hδ hR hR2 ξ)

end PDELibNextR31.ExpandedEnergy
