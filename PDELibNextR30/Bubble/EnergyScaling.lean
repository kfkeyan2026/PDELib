import PDELibNextR29.Bubble.CompactEnergyBubble
import PDELibNextR29.Bubble.SmoothBubbleParameters
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Actual planar scale and centre invariance of compact bubble energy

Original private PDELib R30 proofs by OpenAI Codex (contributor physical_energy_r30).
The two-dimensional Jacobian cancels the actual inverse-square Laplacian
scaling. These are identities for genuine Lebesgue integrals of the actual
smooth compact fields, not prescribed energy forms or assumed scale bounds.
Mathlib Haar change-of-variable APIs, the inherited DifferentialGeometry
integration by parts, and all inherited authorship/license notices apply.
Personal research use only; no publication or external transmission.
This ordinary source Gram is not a coercivity theorem for a Jacobi complement.
-/
noncomputable section
set_option maxHeartbeats 1000000
open Set MeasureTheory InnerProductSpace
namespace PDELibNextR30.EnergyScaling
open PDELibNextR29.SmoothBubbleBasis
open PDELibNextR29.SmoothBubbleParameters
open PDELibNextR29.CompactEnergyBubble
open PDELibNextR28.EnergyLocal (energyDensity)

/-- The actual plane area Jacobian cancels an inverse-square coefficient. -/
theorem integral_rescaled_density {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (f : ℂ → ℝ) :
    (∫ z, δ⁻¹^2 * f (δ⁻¹ • (z-ξ))) = ∫ z, f z := by
  rw [integral_const_mul]
  rw [integral_sub_right_eq_self (μ:=volume) (fun z : ℂ => f (δ⁻¹ • z)) ξ]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume f hδ.le]
  simp only [Complex.finrank_real_complex,smul_eq_mul]
  field_simp

/-- Every genuine source/test Gram entry is independent of scale and centre. -/
theorem sourceGram_eq_unit {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    sourceGram hδ ξ=sourceGram (by norm_num : (0:ℝ)<1) 0 := by
  ext i j
  unfold sourceGram
  calc
    _ = ∫ z, δ⁻¹^2 * ((-Laplacian.laplacian (basis (by norm_num : (0:ℝ)<1) 0 i)
        (δ⁻¹ • (z-ξ))) * basis (by norm_num : (0:ℝ)<1) 0 j (δ⁻¹ • (z-ξ))) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [source_scaling hδ ξ,basis_scaling hδ ξ]
      ring
    _ = _ := integral_rescaled_density hδ ξ (fun z : ℂ =>
      (-Laplacian.laplacian (basis (by norm_num : (0:ℝ)<1) 0 i) z) *
        basis (by norm_num : (0:ℝ)<1) 0 j z)

/-- The real gradient energy of every fixed coefficient combination is scale
and centre invariant in the physical plane. -/
theorem combination_energy_eq_unit {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (a : Fin 3 → ℝ) :
    (∫ x, energyDensity (combination hδ ξ a) x)=
      ∫ x, energyDensity (combination (by norm_num : (0:ℝ)<1) 0 a) x := by
  rw [←PDELibNextR29.CompactEnergy.source_energy_eq (combination_smooth hδ ξ a 2)
    (combination_compact hδ ξ a),sourceGram_quadratic,sourceGram_eq_unit]
  rw [←sourceGram_quadratic, PDELibNextR29.CompactEnergy.source_energy_eq
    (combination_smooth (by norm_num : (0:ℝ)<1) 0 a 2)
    (combination_compact (by norm_num : (0:ℝ)<1) 0 a)]

/-- The determinant of the actual finite source Gram is a single positive
constant, independent of the concentrating parameters. -/
theorem sourceGram_det_eq_unit {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    (sourceGram hδ ξ).det=(sourceGram (by norm_num : (0:ℝ)<1) 0).det := by
  rw [sourceGram_eq_unit]

/-- This is the finite matrix inverse, not a PDE inverse on an infinite space. -/
theorem sourceGram_inv_eq_unit {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    (sourceGram hδ ξ)⁻¹=(sourceGram (by norm_num : (0:ℝ)<1) 0)⁻¹ := by
  rw [sourceGram_eq_unit]

end PDELibNextR30.EnergyScaling
