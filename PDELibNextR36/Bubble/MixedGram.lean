import PDELibNextR29.Bubble.SmoothBubbleSource
import PDELibNextR30.Bubble.EnergyScaling
import PDELibNextR30.Bubble.JacobiDefectModes
import PDELibNextR31.Bubble.LogJacobi

/-!
# The actual multiplier source/test matrix with a wider logarithmic plateau

Original private PDELib R36 proofs by OpenAI Codex (contributor mixed_matrix_r36).
The test has inner radius twice the original one, so it equals the true Jacobi
mode on the entire support of the actual source Q = -Δ(smoothMode).
Actual integration by parts identifies the mixed matrix with a new positive
weighted Gram matrix. It is neither the original moment Gram nor the small
logarithmic defect energy Gram. All inherited author and license notices apply.
Personal research use only; no publication or external transmission.
-/
noncomputable section
set_option maxHeartbeats 200000
open Set Metric MeasureTheory InnerProductSpace
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR36.MixedGram
open PDELibNextR28.BubbleMomentModes (jacobi)
open PDELibNextR28.EnergyJacobi (coefficient coefficient_continuous coefficient_nonneg)
open PDELibNextR29

/-- The genuine logarithmic test leaves the whole fixed source support intact. -/
def test (δ T : ℝ) (ξ : ℂ) (i : Fin 3) (z : ℂ) : ℝ :=
  PDELibNextR31.LogCutoff.cutoff (2*(δ*Real.exp 1)) T ξ z * jacobi δ ξ i z

theorem test_smooth {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (i : Fin 3) (n : ℕ∞) : ContDiff ℝ n (test δ T ξ i) :=
  (PDELibNextR31.LogCutoff.cutoff_smooth (by positivity) hT ξ n).mul
    (SmoothBubbleBasis.jacobi_smooth hδ ξ i n)

theorem test_compact {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (i : Fin 3) : HasCompactSupport (test δ T ξ i) :=
  (PDELibNextR31.LogCutoff.cutoff_compact (by positivity) hT ξ).mul_right

theorem test_tsupport {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (i : Fin 3) : tsupport (test δ T ξ i) ⊆ closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T) :=
  tsupport_mul_subset_left.trans
    (PDELibNextR31.LogCutoff.cutoff_tsupport (by positivity) hT ξ)

theorem source_test_eq {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    (i j : Fin 3) (z : ℂ) :
    SmoothBubbleSource.source hδ ξ j z * test δ T ξ i z =
      SmoothBubbleSource.source hδ ξ j z * jacobi δ ξ i z := by
  by_cases hz : z∈tsupport (SmoothBubbleSource.source hδ ξ j)
  · have hr := SmoothBubbleSource.source_tsupport hδ ξ j hz
    have hp : PDELibNextR31.LogCutoff.cutoff (2*(δ*Real.exp 1)) T ξ z=1 :=
      PDELibNextR31.LogCutoff.cutoff_one (by positivity) hT ξ
        (by simpa only [mem_closedBall,dist_eq_norm] using hr)
    simp only [test,hp,one_mul]
  · simp only [image_eq_zero_of_notMem_tsupport hz,zero_mul]

/-- Actual physical mixed matrix, with source index in the column. -/
def matrix {δ : ℝ} (hδ : 0<δ) (T : ℝ) (ξ : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∫ z, SmoothBubbleSource.source hδ ξ j z * test δ T ξ i z

theorem matrix_eq_uncut {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i j : Fin 3) :
    matrix hδ T ξ i j = ∫ z, SmoothBubbleSource.source hδ ξ j z * jacobi δ ξ i z := by
  simp only [matrix,source_test_eq hδ hT]

/-- Integration by parts against the actual noncompact Jacobi mode is valid
because the source is the Laplacian of a genuinely compact smooth field. -/
theorem matrix_eq_weighted {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i j : Fin 3) :
    matrix hδ T ξ i j = ∫ z, SmoothBubbleBasis.cutoff hδ ξ z * coefficient δ ξ z *
      jacobi δ ξ i z * jacobi δ ξ j z := by
  rw [matrix_eq_uncut hδ hT]
  have H := integral_smul_laplacian_eq_integral_laplacian_smul (μ:=volume)
    (SmoothBubbleBasis.basis_smooth hδ ξ j 2) (SmoothBubbleBasis.basis_compact hδ ξ j)
    (f:=jacobi δ ξ i) (fun z _ => (SmoothBubbleBasis.jacobi_smooth hδ ξ i 2).contDiffAt)
  simp only [smul_eq_mul] at H
  calc
    _ = -(∫ z, Laplacian.laplacian (SmoothBubbleBasis.basis hδ ξ j) z * jacobi δ ξ i z) := by
      simp only [SmoothBubbleSource.source,neg_mul,integral_neg]
    _ = -(∫ z, SmoothBubbleBasis.basis hδ ξ j z * Laplacian.laplacian (jacobi δ ξ i) z) := by
      rw [H]
    _ = _ := by
      rw [←integral_neg]
      apply integral_congr_ae
      filter_upwards [] with z
      have he := PDELibNextR30.JacobiDefectModes.jacobi_equation hδ ξ i z
      dsimp [SmoothBubbleBasis.basis]
      rw [show Laplacian.laplacian (jacobi δ ξ i) z = -(coefficient δ ξ z * jacobi δ ξ i z) by linarith]
      ring

theorem weighted_integrable {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (i j : Fin 3) :
    Integrable (fun z => SmoothBubbleBasis.cutoff hδ ξ z * coefficient δ ξ z *
      jacobi δ ξ i z * jacobi δ ξ j z) :=
  ((((SmoothBubbleBasis.cutoff hδ ξ).continuous.mul (coefficient_continuous hδ ξ)).mul
    (SmoothBubbleBasis.jacobi_smooth hδ ξ i 0).continuous).mul
    (SmoothBubbleBasis.jacobi_smooth hδ ξ j 0).continuous).integrable_of_hasCompactSupport
      (((SmoothBubbleBasis.cutoff hδ ξ).hasCompactSupport.mul_right).mul_right).mul_right

theorem matrix_symmetric {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (i j : Fin 3) :
    matrix hδ T ξ i j = matrix hδ T ξ j i := by
  rw [matrix_eq_weighted hδ hT,matrix_eq_weighted hδ hT]
  congr 1
  funext z
  ring

/-- Exact scale, centre, and transition-width independence of the mixed matrix. -/
theorem matrix_eq_unit {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) :
    matrix hδ T ξ = matrix (by norm_num : (0:ℝ)<1) 1 0 := by
  ext i j
  rw [matrix_eq_uncut hδ hT,matrix_eq_uncut (by norm_num : (0:ℝ)<1) (by norm_num)]
  calc
    _ = ∫ z, δ⁻¹^2 * (SmoothBubbleSource.source (by norm_num : (0:ℝ)<1) 0 j
      (δ⁻¹ • (z-ξ)) * jacobi 1 0 i (δ⁻¹ • (z-ξ))) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [SmoothBubbleSource.source,SmoothBubbleParameters.source_scaling hδ,
        SmoothBubbleParameters.jacobi_scaling hδ]
      dsimp only [SmoothBubbleSource.source]
      ring
    _ = _ := PDELibNextR30.EnergyScaling.integral_rescaled_density hδ ξ
      (fun z : ℂ => SmoothBubbleSource.source (by norm_num : (0:ℝ)<1) 0 j z * jacobi 1 0 i z)

def combination (δ : ℝ) (ξ : ℂ) (a : Fin 3 → ℝ) (z : ℂ) : ℝ :=
  ∑ i : Fin 3, a i * jacobi δ ξ i z

theorem quadratic_eq {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) (a : Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, a i*a j*matrix hδ T ξ i j) =
      ∫ z, SmoothBubbleBasis.cutoff hδ ξ z*coefficient δ ξ z*(combination δ ξ a z)^2 := by
  have he : (fun z => SmoothBubbleBasis.cutoff hδ ξ z*coefficient δ ξ z*(combination δ ξ a z)^2)=
      fun z => ∑ i : Fin 3, ∑ j : Fin 3, (a i*a j)*(SmoothBubbleBasis.cutoff hδ ξ z*
        coefficient δ ξ z*jacobi δ ξ i z*jacobi δ ξ j z) := by
    funext z
    dsimp [combination]
    rw [sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · simp only [integral_const_mul,matrix_eq_weighted hδ hT]
    · intro j _
      exact (weighted_integrable hδ ξ i j).const_mul (a i*a j)
  · intro i _
    exact integrable_finsetSum _ (fun j _ => (weighted_integrable hδ ξ i j).const_mul (a i*a j))

/-- Strict positivity uses actual independence of the smooth compact modes;
that independence alone is taken from the original physical moment computation. -/
theorem quadratic_pos {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    {a : Fin 3 → ℝ} (ha : a≠0) : 0<∑ i : Fin 3, ∑ j : Fin 3, a i*a j*matrix hδ T ξ i j := by
  rw [quadratic_eq hδ hT]
  have hg : Continuous (combination δ ξ a) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul
      (SmoothBubbleBasis.jacobi_smooth hδ ξ i 0).continuous)
  have hn : CompactEnergyBubble.combination hδ ξ a≠0 :=
    fun h => ha ((CompactEnergyBubble.combination_eq_zero_iff hδ ξ a).mp h)
  obtain ⟨z,hz⟩ : ∃ z,CompactEnergyBubble.combination hδ ξ a z≠0 := by
    by_contra h
    apply hn
    funext z
    exact not_not.mp (not_exists.mp h z)
  have he : CompactEnergyBubble.combination hδ ξ a z=
      SmoothBubbleBasis.cutoff hδ ξ z*combination δ ξ a z := by
    simp only [CompactEnergyBubble.combination,SmoothBubbleBasis.basis,combination,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he] at hz
  have hc : 0<SmoothBubbleBasis.cutoff hδ ξ z :=
    lt_of_le_of_ne (SmoothBubbleBasis.cutoff hδ ξ).nonneg
      (Ne.symm (fun h => hz (by rw [h,zero_mul])))
  have hv : 0<coefficient δ ξ z := by unfold coefficient; positivity
  have hz' : combination δ ξ a z≠0 := fun h => hz (by rw [h,mul_zero])
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    ((((SmoothBubbleBasis.cutoff hδ ξ).continuous.mul (coefficient_continuous hδ ξ)).mul (hg.pow 2)))
    (((SmoothBubbleBasis.cutoff hδ ξ).hasCompactSupport.mul_right).mul_right)
    (fun z => mul_nonneg (mul_nonneg (SmoothBubbleBasis.cutoff hδ ξ).nonneg
      (coefficient_nonneg δ ξ z)) (sq_nonneg _))
  exact ne_of_gt (mul_pos (mul_pos hc hv) (sq_pos_of_ne_zero hz'))

theorem matrix_posDef {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) :
    (matrix hδ T ξ).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    exact matrix_symmetric hδ hT ξ j i
  · intro a ha
    convert quadratic_pos hδ hT ξ ha using 1
    simp only [dotProduct,Matrix.mulVec,star_trivial,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem matrix_det_pos {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) :
    0<(matrix hδ T ξ).det := (matrix_posDef hδ hT ξ).det_pos

theorem matrix_isUnit {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ) :
    IsUnit (matrix hδ T ξ) := (matrix_posDef hδ hT ξ).isUnit

end PDELibNextR36.MixedGram
