import PDELibNextR32.Bubble.LogEnergySpan

/-!
# The logarithmic Gram is the actual Jacobi source/test pairing

Original private PDELib R32 proofs by OpenAI Codex (contributor log_energy_span_r32).
Every entry below is computed from the true Laplacian and true Liouville
potential. Compact-field integration by parts, genuine finite sums, and
polarization identify this physical matrix with R32's localized Gram.
No weak-PDE identity or desired bound is supplied as an assumption.
Preserve inherited PDELib, Mathlib and DifferentialGeometry author/license
notices. Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric MeasureTheory InnerProductSpace Filter
open scoped Topology
namespace PDELibNextR32.LogEnergyPairing
open PDELibNextR31
open LogEnergySpan
open PDELibNextR28.EnergyJacobi (coefficient coefficient_continuous)
open PDELibNextR28.EnergyLocal (energyDensity gradientPair)
open PDELibNextR29.CompactEnergy

/-- Each entry uses the actual source of the actual logarithmically cut field. -/
def physicalGram (δ T : ℝ) (ξ : ℂ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  ∫ z, (-Laplacian.laplacian (LogJacobi.basis δ T ξ i) z -
    coefficient δ ξ z*LogJacobi.basis δ T ξ i z)*LogJacobi.basis δ T ξ j z

theorem source_integrable {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i j : Fin 3) :
    Integrable (fun z => -Laplacian.laplacian (LogJacobi.basis δ T ξ i) z *
      LogJacobi.basis δ T ξ j z) :=
  source_pair_integrable (LogJacobi.basis_smooth hδ hT ξ i 2)
    (LogJacobi.basis_smooth hδ hT ξ j 0).continuous (LogJacobi.basis_compact hδ hT ξ j)

theorem potential_integrable {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i j : Fin 3) :
    Integrable (fun z => coefficient δ ξ z*LogJacobi.basis δ T ξ i z*LogJacobi.basis δ T ξ j z) :=
  (((coefficient_continuous hδ ξ).mul (LogJacobi.basis_smooth hδ hT ξ i 0).continuous).mul
    (LogJacobi.basis_smooth hδ hT ξ j 0).continuous).integrable_of_hasCompactSupport
    (LogJacobi.basis_compact hδ hT ξ j).mul_left

theorem physicalGram_integrable {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i j : Fin 3) :
    Integrable (fun z => (-Laplacian.laplacian (LogJacobi.basis δ T ξ i) z -
      coefficient δ ξ z*LogJacobi.basis δ T ξ i z)*LogJacobi.basis δ T ξ j z) := by
  simp_rw [sub_mul]
  exact (source_integrable hδ hT ξ i j).sub (potential_integrable hδ hT ξ i j)

theorem physicalGram_eq_sub {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i j : Fin 3) :
    physicalGram δ T ξ i j =
      (∫ z, -Laplacian.laplacian (LogJacobi.basis δ T ξ i) z * LogJacobi.basis δ T ξ j z) -
      ∫ z, coefficient δ ξ z*LogJacobi.basis δ T ξ i z*LogJacobi.basis δ T ξ j z := by
  unfold physicalGram
  simp_rw [sub_mul]
  exact integral_sub (source_integrable hδ hT ξ i j) (potential_integrable hδ hT ξ i j)

theorem physicalGram_symmetric {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i j : Fin 3) :
    physicalGram δ T ξ i j = physicalGram δ T ξ j i := by
  rw [physicalGram_eq_sub hδ hT,physicalGram_eq_sub hδ hT,
    source_pair_symmetric (LogJacobi.basis_smooth hδ hT ξ i 2)
      (LogJacobi.basis_smooth hδ hT ξ j 2)
      (LogJacobi.basis_compact hδ hT ξ i) (LogJacobi.basis_compact hδ hT ξ j)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with z
  ring

theorem combination_laplacian {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (a : Fin 3 → ℝ) (z : ℂ) :
    Laplacian.laplacian (combination δ T ξ a) z =
      ∑ i : Fin 3, a i * Laplacian.laplacian (LogJacobi.basis δ T ξ i) z := by
  have he := funext (combination_sum δ T ξ a)
  rw [he,PDELibNextR29.CompactEnergyBubble.laplacian_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    exact laplacian_smul (a i) (LogJacobi.basis_smooth hδ hT ξ i 2).contDiffAt
  · intro i
    exact contDiff_const.mul (LogJacobi.basis_smooth hδ hT ξ i 2)

/-- Actual residual pairing of two finite fields expands into the physical matrix. -/
theorem pairing_matrix {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (a b : Fin 3 → ℝ) :
    (∫ z, (-Laplacian.laplacian (combination δ T ξ a) z -
      coefficient δ ξ z * combination δ T ξ a z) * combination δ T ξ b z) =
      ∑ i : Fin 3, ∑ j : Fin 3, a i*b j*physicalGram δ T ξ i j := by
  have he : (fun z => (-Laplacian.laplacian (combination δ T ξ a) z -
      coefficient δ ξ z * combination δ T ξ a z) * combination δ T ξ b z) =
      fun z => ∑ i : Fin 3, ∑ j : Fin 3, (a i*b j)*
        ((-Laplacian.laplacian (LogJacobi.basis δ T ξ i) z -
          coefficient δ ξ z*LogJacobi.basis δ T ξ i z)*LogJacobi.basis δ T ξ j z) := by
    funext z
    rw [combination_laplacian hδ hT,combination_sum,combination_sum]
    simp only [←Finset.sum_neg_distrib,Finset.mul_sum,←Finset.sum_sub_distrib,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · simp only [integral_const_mul,physicalGram]
    · intro j _
      exact (physicalGram_integrable hδ hT ξ i j).const_mul (a i*b j)
  · intro i _
    exact integrable_finsetSum _ (fun j _ => (physicalGram_integrable hδ hT ξ i j).const_mul (a i*b j))

/-- No matrix is substituted for the actual quadratic without proving equality. -/
theorem physicalGram_quadratic {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (a : Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, a i*a j*physicalGram δ T ξ i j) = energy δ T ξ a := by
  rw [←pairing_matrix hδ hT]
  simp_rw [sub_mul]
  have hs := source_pair_integrable (combination_smooth hδ hT ξ a 2)
    (combination_smooth hδ hT ξ a 0).continuous (combination_compact hδ hT ξ a)
  have hp : Integrable (fun z => coefficient δ ξ z*combination δ T ξ a z*combination δ T ξ a z) :=
    (((coefficient_continuous hδ ξ).mul (combination_smooth hδ hT ξ a 0).continuous).mul
      (combination_smooth hδ hT ξ a 0).continuous).integrable_of_hasCompactSupport
      (combination_compact hδ hT ξ a).mul_left
  rw [integral_sub hs hp,source_energy_eq (combination_smooth hδ hT ξ a 2) (combination_compact hδ hT ξ a)]
  unfold energy
  congr 1
  apply integral_congr_ae
  filter_upwards [] with z
  ring

private theorem symmetric_matrix_eq_of_quadratic (M N : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : ∀i j,M i j=M j i) (hN : ∀i j,N i j=N j i)
    (hQ : ∀a : Fin 3→ℝ, (∑i,∑j,a i*a j*M i j)=(∑i,∑j,a i*a j*N i j)) : M=N := by
  have diag (i : Fin 3) : M i i=N i i := by
    have h := hQ (Pi.single i 1)
    simpa [Pi.single_apply] using h
  ext i j
  have h := hQ (Pi.single i 1+Pi.single j 1)
  simp only [Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib] at h
  simp [Pi.single_apply] at h
  rw [hM j i,hN j i,diag i,diag j] at h
  linarith

/-- Direct identification with the true Jacobi source/test matrix, including cross entries. -/
theorem physicalGram_eq_energyGram {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) :
    physicalGram δ T ξ = energyGram δ T ξ := by
  apply symmetric_matrix_eq_of_quadratic _ _ (physicalGram_symmetric hδ hT ξ) (gram_symmetric δ T ξ)
  intro a
  rw [physicalGram_quadratic hδ hT,gram_quadratic hδ hT]

/-- Bilinear localization for two independently chosen actual Jacobi combinations. -/
theorem pairing_eq_cutoff {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (a b : Fin 3 → ℝ) :
    (∫ z, (-Laplacian.laplacian (combination δ T ξ a) z -
      coefficient δ ξ z * combination δ T ξ a z) * combination δ T ξ b z) =
    ∫ z, PDELibNextR30.EnergyLocalization.uncutCombination δ ξ a z *
      PDELibNextR30.EnergyLocalization.uncutCombination δ ξ b z *
      energyDensity (LogJacobi.cutoff δ T ξ) z := by
  rw [pairing_matrix hδ hT,physicalGram_eq_energyGram hδ hT]
  have he : (fun z => PDELibNextR30.EnergyLocalization.uncutCombination δ ξ a z *
      PDELibNextR30.EnergyLocalization.uncutCombination δ ξ b z * energyDensity (LogJacobi.cutoff δ T ξ) z) =
      fun z => ∑ i : Fin 3, ∑ j : Fin 3,
        (a i*b j)*(PDELibNextR28.BubbleMomentModes.jacobi δ ξ i z *
          PDELibNextR28.BubbleMomentModes.jacobi δ ξ j z * energyDensity (LogJacobi.cutoff δ T ξ) z) := by
    funext z
    simp only [PDELibNextR30.EnergyLocalization.uncutCombination,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · simp only [integral_const_mul,energyGram]
    · intro j _
      exact (gram_integrable hδ hT ξ i j).const_mul (a i*b j)
  · intro i _
    exact integrable_finsetSum _ (fun j _ => (gram_integrable hδ hT ξ i j).const_mul (a i*b j))


/-- The residual pairing is also the original mixed gradient-minus-potential energy. -/
theorem pairing_eq_gradient {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (a b : Fin 3 → ℝ) :
    (∫ z, (-Laplacian.laplacian (combination δ T ξ a) z -
      coefficient δ ξ z * combination δ T ξ a z) * combination δ T ξ b z) =
      (∫ z, gradientPair (combination δ T ξ a) (combination δ T ξ b) z) -
      ∫ z, coefficient δ ξ z * combination δ T ξ a z * combination δ T ξ b z := by
  simp_rw [sub_mul]
  have hs := source_pair_integrable (combination_smooth hδ hT ξ a 2)
    (combination_smooth hδ hT ξ b 0).continuous (combination_compact hδ hT ξ b)
  have hp : Integrable (fun z => coefficient δ ξ z*combination δ T ξ a z*combination δ T ξ b z) :=
    (((coefficient_continuous hδ ξ).mul (combination_smooth hδ hT ξ a 0).continuous).mul
      (combination_smooth hδ hT ξ b 0).continuous).integrable_of_hasCompactSupport
      (combination_compact hδ hT ξ b).mul_left
  rw [integral_sub hs hp,source_pair_eq_gradient (combination_smooth hδ hT ξ a 2)
    (combination_smooth hδ hT ξ b 1) (combination_compact hδ hT ξ b)]

/-- Actual source/test entries, including off-diagonal terms, decay uniformly. -/
theorem physicalGram_abs_le {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i j : Fin 3) :
    |physicalGram δ T ξ i j| ≤ LogCutoffEnergy.energyConstant/T := by
  rw [physicalGram_eq_energyGram hδ hT]
  exact gram_abs_le hδ hT ξ i j

/-- Uniform bilinear smallness holds for any two coefficient vectors. -/
theorem pairing_abs_le {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (a b : Fin 3 → ℝ) :
    |∫ z, (-Laplacian.laplacian (combination δ T ξ a) z -
      coefficient δ ξ z * combination δ T ξ a z) * combination δ T ξ b z| ≤
      9*‖a‖*‖b‖*(LogCutoffEnergy.energyConstant/T) := by
  rw [pairing_eq_cutoff hδ hT]
  have hi : Integrable (energyDensity (LogJacobi.cutoff δ T ξ)) :=
    LogCutoffEnergy.energy_integrable (by positivity) hT ξ
  have h := norm_integral_le_of_norm_le (hi.const_mul ((3*‖a‖)*(3*‖b‖)))
    (f:= fun z => PDELibNextR30.EnergyLocalization.uncutCombination δ ξ a z *
      PDELibNextR30.EnergyLocalization.uncutCombination δ ξ b z * energyDensity (LogJacobi.cutoff δ T ξ) z) (by
      filter_upwards [] with z
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (PDELibNextR28.EnergyLocal.energyDensity_nonneg _ z)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (uncut_abs_le hδ ξ a z)
        (uncut_abs_le hδ ξ b z) (abs_nonneg _) (by positivity))
        (PDELibNextR28.EnergyLocal.energyDensity_nonneg _ z))
  rw [Real.norm_eq_abs,integral_const_mul] at h
  have heq : (∫ z, energyDensity (LogJacobi.cutoff δ T ξ) z)=LogCutoffEnergy.energyConstant/T :=
    LogCutoffEnergy.energy_eq (by positivity) hT ξ
  rw [heq] at h
  convert h using 1; ring

end PDELibNextR32.LogEnergyPairing
