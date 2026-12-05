import PDELibNextR31.Bubble.LogJacobi
import PDELibNextR30.Bubble.EnergyLocalization

/-!
# Uniform logarithmic energy control of the actual three-mode Jacobi span

Original private PDELib R32 proofs by OpenAI Codex (contributor log_energy_span_r32).
The uncut combinations and their actual Jacobi PDE are the R30 constructions;
R31 supplies the genuine logarithmic cutoff and its exact planar energy.
The full potential-subtracted quadratic is identified with a finite integral
Gram matrix before its induced operator bound is derived. These results concern
only the actual three-dimensional cutoff-mode family, not the whole PDE
complement or an infinite-dimensional uniform right inverse. All inherited
PDELib, Mathlib and DifferentialGeometry authors/license notices are retained.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric MeasureTheory InnerProductSpace Filter
open scoped Topology
namespace PDELibNextR32.LogEnergySpan
open PDELibNextR28.BubbleMomentModes (jacobi weight gram)
open PDELibNextR28.EnergyJacobi (coefficient)
open PDELibNextR28.EnergyLocal (energyDensity energyDensity_nonneg)
open PDELibNextR30.EnergyLocalization (uncutCombination uncut_smooth uncut_equation)
open PDELibNextR31

/-- The actual physical field, with one common logarithmic cutoff. -/
def combination (δ T : ℝ) (ξ : ℂ) (a : Fin 3 → ℝ) (z : ℂ) : ℝ :=
  LogJacobi.cutoff δ T ξ z * uncutCombination δ ξ a z

theorem combination_sum (δ T : ℝ) (ξ : ℂ) (a : Fin 3 → ℝ) (z : ℂ) :
    combination δ T ξ a z = ∑ i : Fin 3, a i * LogJacobi.basis δ T ξ i z := by
  simp only [combination,uncutCombination,Finset.mul_sum,LogJacobi.basis]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem combination_smooth {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (a : Fin 3 → ℝ) (n : ℕ∞) : ContDiff ℝ n (combination δ T ξ a) :=
  (LogJacobi.cutoff_smooth hδ hT ξ n).mul (uncut_smooth hδ ξ a n)

theorem combination_compact {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (a : Fin 3 → ℝ) : HasCompactSupport (combination δ T ξ a) :=
  (LogJacobi.cutoff_compact hδ hT ξ).mul_right

theorem combination_tsupport {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (a : Fin 3 → ℝ) :
    tsupport (combination δ T ξ a) ⊆ closedBall ξ ((δ*Real.exp 1)*Real.exp T) :=
  tsupport_mul_subset_left.trans (PDELibNextR31.LogCutoff.cutoff_tsupport (by positivity) hT ξ)

/-- The actual original physical moments recover every coefficient exactly. -/
theorem moment_combination {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (a : Fin 3 → ℝ) (i : Fin 3) :
    (∫ z, weight δ ξ i z * combination δ T ξ a z) = gram i * a i := by
  have he : (fun z => weight δ ξ i z * combination δ T ξ a z) =
      fun z => ∑ j : Fin 3, a j * (weight δ ξ i z * LogJacobi.basis δ T ξ j z) := by
    funext z
    rw [combination_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,integral_finsetSum]
  · simp only [integral_const_mul,LogJacobi.basis_gram hδ hT]
    simp [mul_comm]
  · intro j _
    exact (((PDELibNextR28.BubbleMomentModes.weight_continuous hδ ξ i).mul
      (LogJacobi.basis_smooth hδ hT ξ j 0).continuous).integrable_of_hasCompactSupport
        (PDELibNextR28.BubbleMomentModes.weight_compact hδ ξ i).mul_right).const_mul (a j)

theorem combination_eq_zero_iff {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (a : Fin 3 → ℝ) : combination δ T ξ a=0 ↔ a=0 := by
  constructor
  · intro hz
    funext i
    have h := moment_combination hδ hT ξ a i
    rw [hz] at h
    simp only [Pi.zero_apply,mul_zero,integral_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt (PDELibNextR28.BubbleMomentModes.gram_pos i))
  · rintro rfl
    funext z
    simp [combination,uncutCombination]

/-- The true potential-subtracted physical energy; the negative term is retained. -/
def energy (δ T : ℝ) (ξ : ℂ) (a : Fin 3 → ℝ) : ℝ :=
  (∫ z, energyDensity (combination δ T ξ a) z) -
    ∫ z, coefficient δ ξ z * (combination δ T ξ a z)^2

/-- The real Jacobi PDE, not an energy assumption, gives exact localization. -/
theorem energy_eq {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (a : Fin 3 → ℝ) :
    energy δ T ξ a = ∫ z, (uncutCombination δ ξ a z)^2 *
      energyDensity (LogJacobi.cutoff δ T ξ) z :=
  PDELibNextR30.EnergyLocalizationBasic.jacobi_cutoff_energy
    (uncut_smooth hδ ξ a 2) (uncut_equation hδ ξ a)
    (LogJacobi.cutoff_smooth hδ hT ξ 1) (LogJacobi.cutoff_compact hδ hT ξ)

theorem energy_nonneg {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (a : Fin 3 → ℝ) : 0≤energy δ T ξ a := by
  rw [energy_eq hδ hT]
  exact integral_nonneg (fun z => mul_nonneg (sq_nonneg _) (energyDensity_nonneg _ z))

/-- Coefficient norm is the standard finite-product sup norm. -/
theorem uncut_abs_le {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (a : Fin 3 → ℝ) (z : ℂ) :
    |uncutCombination δ ξ a z| ≤ 3*‖a‖ := by
  calc
    _ ≤ ∑ i : Fin 3, |a i * jacobi δ ξ i z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ‖a‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (PDELibNextR28.BubbleMomentDomain.jacobi_abs_le hδ ξ i z)
        (abs_nonneg _)).trans (by simpa only [mul_one,Real.norm_eq_abs] using norm_le_pi_norm a i)
    _ = _ := by simp

/-- Uniform in positive bubble scale and arbitrary moving centre, for every coefficient vector. -/
theorem energy_le {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (a : Fin 3 → ℝ) :
    energy δ T ξ a ≤ 9*‖a‖^2*(LogCutoffEnergy.energyConstant/T) := by
  rw [energy_eq hδ hT]
  have hed := PDELibNextR29.CompactEnergy.density_continuous (LogJacobi.cutoff_smooth hδ hT ξ 2)
  have hec := PDELibNextR29.CompactEnergy.density_compact (LogJacobi.cutoff_compact hδ hT ξ)
  have hei : Integrable (energyDensity (LogJacobi.cutoff δ T ξ)) := hed.integrable_of_hasCompactSupport hec
  have hw : Integrable (fun z => (uncutCombination δ ξ a z)^2 * energyDensity (LogJacobi.cutoff δ T ξ) z) := (((uncut_smooth hδ ξ a 0).continuous.pow 2).mul hed).integrable_of_hasCompactSupport hec.mul_left
  calc
    _ ≤ ∫ z, (3*‖a‖)^2 * energyDensity (LogJacobi.cutoff δ T ξ) z := by
      apply integral_mono hw (hei.const_mul _)
      intro z
      apply mul_le_mul_of_nonneg_right _ (energyDensity_nonneg _ z)
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (uncut_abs_le hδ ξ a z)
    _ = _ := by
      rw [integral_const_mul]
      have heq : (∫ z, energyDensity (LogJacobi.cutoff δ T ξ) z)=LogCutoffEnergy.energyConstant/T :=
        LogCutoffEnergy.energy_eq (by positivity) hT ξ
      rw [heq]
      ring

/-- This localized Gram is tied below to the actual physical quadratic. -/
def energyGram (δ T : ℝ) (ξ : ℂ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  ∫ z, jacobi δ ξ i z * jacobi δ ξ j z * energyDensity (LogJacobi.cutoff δ T ξ) z

theorem gram_integrable {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i j : Fin 3) :
    Integrable (fun z => jacobi δ ξ i z * jacobi δ ξ j z * energyDensity (LogJacobi.cutoff δ T ξ) z) := by
  exact ((((PDELibNextR29.SmoothBubbleBasis.jacobi_smooth hδ ξ i 0).continuous.mul
    (PDELibNextR29.SmoothBubbleBasis.jacobi_smooth hδ ξ j 0).continuous).mul
    (PDELibNextR29.CompactEnergy.density_continuous (LogJacobi.cutoff_smooth hδ hT ξ 2))).integrable_of_hasCompactSupport
      (PDELibNextR29.CompactEnergy.density_compact (LogJacobi.cutoff_compact hδ hT ξ)).mul_left)

theorem gram_symmetric (δ T : ℝ) (ξ : ℂ) (i j : Fin 3) :
    energyGram δ T ξ i j = energyGram δ T ξ j i := by
  unfold energyGram
  simp only [mul_comm (jacobi δ ξ i _) (jacobi δ ξ j _)]

/-- Exact matrix representation of the original gradient-minus-potential energy. -/
theorem gram_quadratic {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (a : Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, a i*a j*energyGram δ T ξ i j) = energy δ T ξ a := by
  rw [energy_eq hδ hT]
  have he : (fun z => (uncutCombination δ ξ a z)^2 * energyDensity (LogJacobi.cutoff δ T ξ) z) =
      fun z => ∑ i : Fin 3, ∑ j : Fin 3,
        (a i*a j) * (jacobi δ ξ i z * jacobi δ ξ j z * energyDensity (LogJacobi.cutoff δ T ξ) z) := by
    funext z
    simp only [uncutCombination,pow_two,Finset.sum_mul,Finset.mul_sum]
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
      exact (gram_integrable hδ hT ξ i j).const_mul (a i*a j)
  · intro i _
    exact integrable_finsetSum _ (fun j _ => (gram_integrable hδ hT ξ i j).const_mul (a i*a j))

/-- Actual finite semidefiniteness, without a full-complement coercivity assertion. -/
theorem gram_posSemidef {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) :
    (energyGram δ T ξ).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    exact gram_symmetric δ T ξ j i
  · intro a
    have h := energy_nonneg hδ hT ξ a
    rw [←gram_quadratic hδ hT] at h
    convert h using 1
    simp only [dotProduct,Matrix.mulVec,star_trivial,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring


/-- Every matrix entry has the same scale- and centre-independent bound. -/
theorem gram_abs_le {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (i j : Fin 3) :
    |energyGram δ T ξ i j| ≤ LogCutoffEnergy.energyConstant/T := by
  have hi := LogCutoffEnergy.energy_integrable (show 0<δ*Real.exp 1 by positivity) hT ξ
  have h := norm_integral_le_of_norm_le hi (f := fun z =>
    jacobi δ ξ i z * jacobi δ ξ j z * energyDensity (LogJacobi.cutoff δ T ξ) z) (by
      filter_upwards [] with z
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (energyDensity_nonneg _ z)]
      have hprod : |jacobi δ ξ i z| * |jacobi δ ξ j z| ≤ 1 := by
        simpa only [one_mul] using mul_le_mul
          (PDELibNextR28.BubbleMomentDomain.jacobi_abs_le hδ ξ i z)
          (PDELibNextR28.BubbleMomentDomain.jacobi_abs_le hδ ξ j z)
          (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
      exact (mul_le_mul_of_nonneg_right hprod (energyDensity_nonneg _ z)).trans_eq (one_mul _))
  rw [LogCutoffEnergy.energy_eq (by positivity) hT ξ,Real.norm_eq_abs] at h
  exact h

/-- The finite Gram acts on the ordinary three-coefficient normed space. -/
def gramOperator (δ T : ℝ) (ξ : ℂ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (Matrix.toLin' (energyGram δ T ξ)).toContinuousLinearMap

theorem gramOperator_apply (δ T : ℝ) (ξ : ℂ) (a : Fin 3 → ℝ) (i : Fin 3) :
    gramOperator δ T ξ a i = ∑ j : Fin 3, energyGram δ T ξ i j * a j := rfl

/-- This is the genuine induced operator norm, not merely an entrywise matrix norm. -/
theorem gramOperator_norm_le {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) :
    ‖gramOperator δ T ξ‖ ≤ 3*(LogCutoffEnergy.energyConstant/T) := by
  have hc : 0≤LogCutoffEnergy.energyConstant/T :=
    (div_pos LogCutoffEnergy.energyConstant_pos hT).le
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs,gramOperator_apply]
  calc
    _ ≤ ∑ j : Fin 3, |energyGram δ T ξ i j*a j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, (LogCutoffEnergy.energyConstant/T)*‖a‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (gram_abs_le hδ hT ξ i j)
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a j) (abs_nonneg _) hc
    _ = _ := by simp; ring

/-- Uniform finite-Gram decay allows arbitrary positive scales and moving centres. -/
theorem gramOperator_tendsto_zero {α : Type*} {l : Filter α}
    (δ T : α→ℝ) (ξ : α→ℂ) (hδ : ∀s,0<δ s) (hT : ∀s,0<T s)
    (hlim : Tendsto T l atTop) :
    Tendsto (fun s => gramOperator (δ s) (T s) (ξ s)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hbound : Tendsto (fun s => 3*(LogCutoffEnergy.energyConstant/T s)) l (𝓝 0) := by
    have h : Tendsto (fun s => (3:ℝ)*(LogCutoffEnergy.energyConstant*(T s)⁻¹)) l
        (𝓝 (3*(LogCutoffEnergy.energyConstant*0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlim))
    simpa only [mul_zero,div_eq_mul_inv] using h
  exact squeeze_zero (fun s => norm_nonneg _)
    (fun s => gramOperator_norm_le (hδ s) (hT s) (ξ s)) hbound

/-- All bounded coefficient families, not only individual fixed modes, have vanishing energy. -/
theorem energy_tendsto_zero {α : Type*} {l : Filter α}
    (δ T : α→ℝ) (ξ : α→ℂ) (a : α→Fin 3→ℝ)
    (hδ : ∀s,0<δ s) (hT : ∀s,0<T s)
    (hlim : Tendsto T l atTop) {M : ℝ} (hM : ∀s,‖a s‖≤M) :
    Tendsto (fun s => energy (δ s) (T s) (ξ s) (a s)) l (𝓝 0) := by
  have hbound : Tendsto (fun s => 9*M^2*(LogCutoffEnergy.energyConstant/T s)) l (𝓝 0) := by
    have h : Tendsto (fun s => (9*M^2)*(LogCutoffEnergy.energyConstant*(T s)⁻¹)) l
        (𝓝 ((9*M^2)*(LogCutoffEnergy.energyConstant*0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlim))
    simpa only [mul_zero,div_eq_mul_inv] using h
  apply squeeze_zero (fun s => energy_nonneg (hδ s) (hT s) (ξ s) (a s)) _ hbound
  intro s
  apply (energy_le (hδ s) (hT s) (ξ s) (a s)).trans
  have hs : ‖a s‖^2≤M^2 := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hM s))).mpr (hM s)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num))
    (div_pos LogCutoffEnergy.energyConstant_pos (hT s)).le

end PDELibNextR32.LogEnergySpan
