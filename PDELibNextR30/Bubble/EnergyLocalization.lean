import PDELibNextR30.Bubble.EnergyLocalizationBasic
import PDELibNextR30.Bubble.EnergyScalingJacobi

/-!
# Genuine finite cutoff Jacobi energy from the actual uncut modes

Original private PDELib R30 proofs by OpenAI Codex (contributor physical_energy_r30).
Every uncut mode satisfies the actual Liouville Jacobi PDE, proved in
JacobiDefectModes. Their finite combinations therefore satisfy that PDE;
the exact localized energy is derived, not assumed. Nonnegativity below is
only on the three-dimensional cutoff-mode family. It does not prove positive
definiteness or coercivity on a PDE complement, nor a uniform Jacobi inverse.
Preserve Mathlib, PDELib and DifferentialGeometry authors/license notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set MeasureTheory InnerProductSpace
namespace PDELibNextR30.EnergyLocalization
open PDELibNextR29.SmoothBubbleBasis
open PDELibNextR29.CompactEnergyBubble
open PDELibNextR28.BubbleMomentModes (jacobi)
open PDELibNextR28.EnergyJacobi (coefficient)
open PDELibNextR28.EnergyLocal (energyDensity energyDensity_nonneg)
open EnergyScalingJacobi

/-- Actual full-plane combination of the three uncut Jacobi modes. -/
def uncutCombination (δ : ℝ) (ξ : ℂ) (a : Fin 3 → ℝ) (x : ℂ) : ℝ :=
  ∑ i : Fin 3, a i*jacobi δ ξ i x

theorem uncut_smooth {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (a : Fin 3 → ℝ)
    (n : ℕ∞) : ContDiff ℝ n (uncutCombination δ ξ a) :=
  ContDiff.sum (fun i _ => contDiff_const.mul (jacobi_smooth hδ ξ i n))

/-- The common cutoff really factors out of the original R29 combination. -/
theorem combination_factor {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (a : Fin 3 → ℝ) :
    combination hδ ξ a=fun x => cutoff hδ ξ x*uncutCombination δ ξ a x := by
  funext x
  simp only [combination,basis,uncutCombination,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The homogeneous equation is discharged for the actual mode combination. -/
theorem uncut_equation {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (a : Fin 3 → ℝ) (x : ℂ) :
    -Laplacian.laplacian (uncutCombination δ ξ a) x=
      coefficient δ ξ x*uncutCombination δ ξ a x := by
  unfold uncutCombination
  rw [laplacian_finset_sum]
  · rw [←Finset.sum_neg_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change -Laplacian.laplacian (a i • jacobi δ ξ i) x=
      coefficient δ ξ x*(a i*jacobi δ ξ i x)
    rw [laplacian_smul (a i) (jacobi_smooth hδ ξ i 2).contDiffAt,
      smul_eq_mul,neg_mul_eq_mul_neg,JacobiDefectModes.jacobi_equation hδ ξ]
    ring
  · intro i
    exact contDiff_const.mul (jacobi_smooth hδ ξ i 2)

/-- The finite physical Jacobi quadratic is exactly the cutoff-gradient error.
The negative potential term has been retained and canceled using the true PDE. -/
theorem jacobiGram_quadratic_cutoff {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (a : Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, a i*a j*jacobiGram hδ ξ i j)=
      ∫ x, (uncutCombination δ ξ a x)^2*energyDensity (cutoff hδ ξ) x := by
  rw [jacobiGram_quadratic,combination_factor]
  exact EnergyLocalizationBasic.jacobi_cutoff_energy (uncut_smooth hδ ξ a 2)
    (uncut_equation hδ ξ a) (cutoff hδ ξ).contDiff (cutoff hδ ξ).hasCompactSupport

/-- Nonnegativity is proved only on this actual finite cutoff-mode family. -/
theorem jacobiGram_quadratic_nonneg {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (a : Fin 3 → ℝ) :
    0≤∑ i : Fin 3, ∑ j : Fin 3, a i*a j*jacobiGram hδ ξ i j := by
  rw [jacobiGram_quadratic_cutoff]
  exact integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (energyDensity_nonneg _ x))

/-- The finite-mode Jacobi Gram is semidefinite, without asserting full PDE coercivity. -/
theorem jacobiGram_posSemidef {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    (jacobiGram hδ ξ).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    exact jacobiGram_symmetric hδ ξ j i
  · intro a
    convert jacobiGram_quadratic_nonneg hδ ξ a using 1
    simp only [dotProduct,Matrix.mulVec,star_trivial,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

end PDELibNextR30.EnergyLocalization
