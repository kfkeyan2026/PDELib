module

public import PDELib.Elliptic.WeakCaccioppoli
public import PDELib.Elliptic.BallCutoff

/-! # Scale-invariant interior energy estimate on coordinate balls 
把球上的光滑截断代入弱能量不等式，得到局部 Caccioppoli 估计。
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter InnerProductSpace
open scoped ContDiff
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak

namespace PDELib.Elliptic

variable {m : ℕ}

private theorem inner_ball_energy_le
    (v : Lp (CellVectors m) 2 (volume : Measure (CellCoordinates m)))
    (η : CellCoordinates m → ℝ) (hη : Continuous η) {M r : ℝ}
    (hM : ∀ x, |η x| ≤ M) {a : CellCoordinates m}
    (hone : ∀ x ∈ ball a r, η x = 1) :
    (∫ x in ball a r, ‖v x‖ ^ 2) ≤ ‖cutoffL2 η hη hM v‖ ^ 2 := by
  let P := cutoffL2 η hη hM v
  calc
    _ = ∫ x in ball a r, inner ℝ (P x) (P x) := by
      apply setIntegral_congr_ae measurableSet_ball
      filter_upwards [cutoffL2_ae η hη hM v] with x hx
      intro hmem
      change P x = η x • v x at hx
      simp [hx, hone x hmem]
    _ ≤ ∫ x, inner ℝ (P x) (P x) :=
      setIntegral_le_integral (L2.integrable_inner (𝕜 := ℝ) P P)
        (Eventually.of_forall fun _ ↦ real_inner_self_nonneg)
    _ = _ := by rw [← L2.inner_def, real_inner_self_eq_norm_sq]

private theorem cutoff_derivative_energy_le
    (u : Lp ℝ 2 (volume : Measure (CellCoordinates m)))
    (η : CellCoordinates m → ℝ) (hη : ContDiff ℝ 1 η)
    {B : Set (CellCoordinates m)} (hB : MeasurableSet B) (hs : tsupport η ⊆ B)
    {K : ℝ} (hK : ∀ x, ‖cellGradient η x‖ ≤ K) :
    ‖vectorProductL2 (cellGradient η) (continuous_cellGradient hη) hK u‖ ^ 2 ≤
      K ^ 2 * ∫ x in B, ‖u x‖ ^ 2 := by
  let U := vectorProductL2 (cellGradient η) (continuous_cellGradient hη) hK u
  have hu : Integrable (fun x ↦ ‖u x‖ ^ 2) volume :=
    (Lp.memLp u).integrable_norm_pow (p := 2) (by decide)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hB, ← integral_const_mul]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) U U) ((hu.indicator hB).const_mul _)
  filter_upwards [vectorProductL2_ae (cellGradient η) (continuous_cellGradient hη) hK u] with x hx
  rw [real_inner_self_eq_norm_sq, hx, norm_smul, mul_pow]
  by_cases hmem : x ∈ B
  · rw [indicator_of_mem hmem]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hK x) 2) (sq_nonneg ‖u x‖)
  · have hzero : cellGradient η x = 0 := by
      ext i
      simp [cellGradient_apply, fderiv_of_notMem_tsupport ℝ (fun h ↦ hmem (hs h))]
    simp [hzero, indicator_of_notMem hmem]

/-- The interior Caccioppoli estimate on concentric coordinate balls for a
homogeneous divergence equation with bounded measurable coefficients. The
constant `C` depends only on the dimension. No symmetry of `A` is assumed. -/
theorem exists_ball_caccioppoli_constant (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Set (CellCoordinates m)} (a : CellCoordinates m) (r : ℝ),
      0 < r → ball a (2 * r) ⊆ Ω →
      ∀ (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
        (hA : AEStronglyMeasurable A volume) {lam Λ : ℝ}, 0 < lam → 0 ≤ Λ →
        ∀ (hM : ∀ᵐ x ∂volume, ‖A x‖ ≤ Λ),
        (∀ᵐ x ∂volume, ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) →
        ∀ p : H1Pair m, p ∈ H1Zero univ →
        WeakDivergenceEquation Ω (fieldMultiplierCLM A hA hM p.2)
          (0 : Lp ℝ 2 (volume : Measure (CellCoordinates m))) →
        (∫ x in ball a r, ‖p.2 x‖ ^ 2) ≤
          (4 * Λ ^ 2 / lam ^ 2) * (C / r) ^ 2 * ∫ x in ball a (2 * r), ‖p.1 x‖ ^ 2 := by
  obtain ⟨C, hC, hcut⟩ := exists_dyadic_ball_cutoffs m
  refine ⟨C, hC, ?_⟩
  intro Ω a r hr hball A hA lam Λ hlam hΛ hM hell p hp hweak
  obtain ⟨η, hη, _, hs, hval, hone, hK⟩ := hcut a r hr
  have hηM (x) : |η x| ≤ 1 := by simpa only [abs_of_nonneg (hval x).1] using (hval x).2
  have henergy := weak_caccioppoli A hA hlam hΛ hM hell p hp 0 hweak η hη hηM hK (hs.trans hball)
  simp only [map_zero, norm_zero, zero_mul, zero_add] at henergy
  have hin := inner_ball_energy_le p.2 η hη.continuous hηM (fun x hx ↦ hone x (ball_subset_closedBall hx))
  have hout := cutoff_derivative_energy_le p.1 η (hη.of_le (by simp)) measurableSet_ball hs hK
  have h := (mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ lam / 2)).trans
    (henergy.trans (mul_le_mul_of_nonneg_left hout (by positivity)))
  apply (mul_le_mul_iff_right₀ (show 0 < lam / 2 by positivity)).mp
  calc
    _ ≤ _ := h
    _ = _ := by field_simp; ring

end PDELib.Elliptic
