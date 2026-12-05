import PDELibNextR30.Bubble.EnergyScaling
import PDELibNextR30.Bubble.JacobiDefectModes

/-!
# Actual potential-subtracted bubble Gram and its parameter invariance

Original private PDELib R30 proofs by OpenAI Codex (contributor physical_energy_r30).
Every matrix entry is a genuine planar integral of the actual compact modes
and actual Liouville Jacobi coefficient. The negative potential term is
retained, not discarded or assumed nonnegative. Mathlib Lebesgue integration,
R29's actual energy/Gram proof, and inherited DifferentialGeometry credits
are retained. These identities do not prove Jacobi positivity or a complete
concentration-uniform inverse. Personal research use only; no publication.
-/
noncomputable section
set_option maxHeartbeats 1000000
open Set MeasureTheory InnerProductSpace
namespace PDELibNextR30.EnergyScalingJacobi
open PDELibNextR29.SmoothBubbleBasis PDELibNextR29.SmoothBubbleParameters
open PDELibNextR29.CompactEnergyBubble
open PDELibNextR28.EnergyJacobi (coefficient coefficient_continuous)
open PDELibNextR28.EnergyLocal (energyDensity)

/-- The potential part of the actual finite bubble Gram. -/
def potentialGram {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∫ x, coefficient δ ξ x*basis hδ ξ i x*basis hδ ξ j x

theorem potentialGram_integrable {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i j : Fin 3) :
    Integrable (fun x => coefficient δ ξ x*basis hδ ξ i x*basis hδ ξ j x) :=
  (((coefficient_continuous hδ ξ).mul (basis_continuous hδ ξ i)).mul
    (basis_continuous hδ ξ j)).integrable_of_hasCompactSupport
    ((basis_compact hδ ξ i).mul_left.mul_right)

theorem potentialGram_symmetric {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i j : Fin 3) :
    potentialGram hδ ξ i j=potentialGram hδ ξ j i := by
  unfold potentialGram
  apply integral_congr_ae
  filter_upwards [] with x
  ring

/-- The potential contribution also has the exact scale-invariant two-dimensional
normalization; it cannot be ignored in a Jacobi coercivity argument. -/
theorem potentialGram_eq_unit {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    potentialGram hδ ξ=potentialGram (by norm_num : (0:ℝ)<1) 0 := by
  ext i j
  unfold potentialGram
  calc
    _ = ∫ z, δ⁻¹^2 * (coefficient 1 0 (δ⁻¹ • (z-ξ)) *
        basis (by norm_num : (0:ℝ)<1) 0 i (δ⁻¹ • (z-ξ)) *
        basis (by norm_num : (0:ℝ)<1) 0 j (δ⁻¹ • (z-ξ))) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [JacobiDefectModes.coefficient_scaling hδ ξ,basis_scaling hδ ξ,basis_scaling hδ ξ]
      ring
    _ = _ := EnergyScaling.integral_rescaled_density hδ ξ (fun z : ℂ =>
      coefficient 1 0 z * basis (by norm_num : (0:ℝ)<1) 0 i z *
        basis (by norm_num : (0:ℝ)<1) 0 j z)

/-- Actual projected Jacobi source pairing. No positivity is built into this definition. -/
def jacobiGram {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∫ x, (-Laplacian.laplacian (basis hδ ξ i) x-
    coefficient δ ξ x*basis hδ ξ i x)*basis hδ ξ j x

theorem jacobiGram_eq_sub {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    jacobiGram hδ ξ=sourceGram hδ ξ-potentialGram hδ ξ := by
  ext i j
  change (∫ x, (-Laplacian.laplacian (basis hδ ξ i) x-
    coefficient δ ξ x*basis hδ ξ i x)*basis hδ ξ j x)=_
  simp_rw [sub_mul]
  rw [integral_sub (sourceGram_integrable hδ ξ i j) (potentialGram_integrable hδ ξ i j)]
  rfl

theorem jacobiGram_symmetric {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i j : Fin 3) :
    jacobiGram hδ ξ i j=jacobiGram hδ ξ j i := by
  rw [jacobiGram_eq_sub]
  change sourceGram hδ ξ i j-potentialGram hδ ξ i j=
    sourceGram hδ ξ j i-potentialGram hδ ξ j i
  rw [sourceGram_symmetric hδ ξ i j,potentialGram_symmetric hδ ξ i j]

theorem jacobiGram_eq_unit {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    jacobiGram hδ ξ=jacobiGram (by norm_num : (0:ℝ)<1) 0 := by
  rw [jacobiGram_eq_sub,jacobiGram_eq_sub,EnergyScaling.sourceGram_eq_unit,
    potentialGram_eq_unit]

/-- The potential quadratic matrix is exactly the genuine weighted square
of the physical compact combination. -/
theorem potentialGram_quadratic {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (a : Fin 3 → ℝ) :
    (∫ x, coefficient δ ξ x*(combination hδ ξ a x)^2)=
      ∑ i : Fin 3, ∑ j : Fin 3, a i*a j*potentialGram hδ ξ i j := by
  have he : (fun x => coefficient δ ξ x*(combination hδ ξ a x)^2)=
      fun x => ∑ i : Fin 3, ∑ j : Fin 3,
        (a i*a j)*(coefficient δ ξ x*basis hδ ξ i x*basis hδ ξ j x) := by
    funext x
    simp only [combination,pow_two,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · simp only [integral_const_mul,potentialGram]
    · intro j _
      exact (potentialGram_integrable hδ ξ i j).const_mul (a i*a j)
  · intro i _
    exact integrable_finsetSum _ (fun j _ =>
      (potentialGram_integrable hδ ξ i j).const_mul (a i*a j))

/-- The true Jacobi quadratic includes its full negative potential term. -/
theorem jacobiGram_quadratic {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (a : Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, a i*a j*jacobiGram hδ ξ i j)=
      (∫ x, energyDensity (combination hδ ξ a) x)-
        ∫ x, coefficient δ ξ x*(combination hδ ξ a x)^2 := by
  rw [jacobiGram_eq_sub]
  simp only [Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [←sourceGram_quadratic,←potentialGram_quadratic,
    PDELibNextR29.CompactEnergy.source_energy_eq (combination_smooth hδ ξ a 2)
      (combination_compact hδ ξ a)]

end PDELibNextR30.EnergyScalingJacobi
