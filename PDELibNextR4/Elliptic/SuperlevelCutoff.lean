module
public import PDELib.Elliptic.WeakComparison

/-! Smooth approximations of the positive part, vanishing on a small positive
interval. The slope estimates are uniform in the width of the boundary strip. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace PDELib.Elliptic.SuperlevelCutoff

def slope (ε s : ℝ) := Real.smoothTransition ((s-ε)/ε)
def truncate (ε t : ℝ) := ∫ s in 0..t, slope ε s

theorem smooth_slope (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (slope ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)

theorem hasDeriv (ε t : ℝ) : HasDerivAt (truncate ε) (slope ε t) t :=
  ((smooth_slope ε).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem smooth (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (truncate ε) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (hasDeriv ε t).differentiableAt, ?_⟩
  have h : deriv (truncate ε) = slope ε := funext fun t => (hasDeriv ε t).deriv
  rw [h]; exact smooth_slope ε

theorem slope_bound (ε s : ℝ) : |slope ε s| ≤ 1 := by
  unfold slope
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem vanishes {ε t : ℝ} (he : 0 < ε) (ht : t ≤ ε) : truncate ε t = 0 := by
  have h : (∫ s in 0..t, slope ε s) = ∫ _ in 0..t, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ≤ max 0 t := hs.2
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hs'.trans (max_le he.le ht))) he.le)
  simpa [truncate] using h

theorem error {ε t : ℝ} (he : 0 < ε) (ht : 0 ≤ t) : |truncate ε t - t| ≤ 2*ε := by
  have hnon (y : ℝ) (hy : 0 ≤ y) : 0 ≤ truncate ε y :=
    intervalIntegral.integral_nonneg_of_forall hy (fun _ => Real.smoothTransition.nonneg _)
  have hup : truncate ε t ≤ t := by
    have h := intervalIntegral.integral_mono (μ := volume) (f := slope ε) (g := fun _ => (1:ℝ))
      ht ((smooth_slope ε).continuous.intervalIntegrable _ _) (intervalIntegrable_const)
      (fun s => Real.smoothTransition.le_one _)
    simpa [truncate] using h
  rw [abs_of_nonpos (sub_nonpos.mpr hup)]
  by_cases h : t ≤ 2*ε
  · linarith [hnon t ht]
  · have ht' : 2*ε ≤ t := (lt_of_not_ge h).le
    have hs : (∫ s in (2*ε)..t, slope ε s) = ∫ _ in (2*ε)..t, (1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht'] at hs
      exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ he).mpr (by linarith [hs.1]))
    have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((smooth_slope ε).continuous.intervalIntegrable 0 (2*ε))
      ((smooth_slope ε).continuous.intervalIntegrable (2*ε) t)
    rw [hs] at ha
    change truncate ε (2*ε) + _ = truncate ε t at ha
    simp at ha
    linarith [hnon (2*ε) (by positivity)]

end PDELib.Elliptic.SuperlevelCutoff
