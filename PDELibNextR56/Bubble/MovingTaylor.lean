import PDELibNextR55.Bubble.ProjectedTaylor
import PDELibNextR25.Bubble.HarmonicDiagonalC2
import PDELibNextR37.Bubble.InteriorGeometry
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Actual projected Taylor expansion along arbitrary moving centres

Original private PDELib R56 implementation by OpenAI Codex (contributor taylor_r56).
The actual Perron field's accepted joint C² theorem supplies a strict two-point
derivative. Both comparison points have the same moving centre, so their
difference is exactly the scale times the spatial direction. No centre-speed
bound, target limit, Green symmetry or Robin derivative identity is assumed.
Mathlib and inherited PDELib/DifferentialGeometry authorship is preserved.
Personal research use only; no external code is copied.
-/
noncomputable section
open Set Metric Real Filter Topology
open scoped Asymptotics
namespace PDELibNextR56.MovingTaylor
open PDELibNextR7.MovingProjection
open PDELibNextR55.ProjectedTaylor

/-- Strict differentiability is obtained from the actual joint Perron C² field. -/
theorem regular_joint_hasStrictFDerivAt {D : Domain} {ξ : ℂ}
    (hξ : ξ ∈ D.region) :
    HasStrictFDerivAt (fun q : ℂ × ℂ => regularLift D q.1 q.2)
      (fderiv ℝ (fun q : ℂ × ℂ => regularLift D q.1 q.2) (ξ, ξ)) (ξ, ξ) := by
  have hc : ContDiffAt ℝ 2 (fun q : ℂ × ℂ => regularLift D q.1 q.2) (ξ, ξ) :=
    (PDELibNextR25.HarmonicDiagonalC2.regularLift_joint_contDiffOn_two D).contDiffAt
      ((D.isOpen.prod D.isOpen).mem_nhds ⟨hξ, hξ⟩)
  exact hc.hasStrictFDerivAt_fderiv (by norm_num)

/-- The pure spatial direction of the joint derivative is the genuine spatial
derivative, not the derivative of the diagonal function. -/
theorem regular_joint_spatial_derivative {D : Domain} {ξ : ℂ}
    (hξ : ξ ∈ D.region) (y : ℂ) :
    (fderiv ℝ (fun q : ℂ × ℂ => regularLift D q.1 q.2) (ξ, ξ)) (0, y) =
      (fderiv ℝ (regularLift D ξ) ξ) y := by
  have hf := (regular_joint_hasStrictFDerivAt hξ).hasFDerivAt
  have hj := (hasFDerivAt_const (𝕜 := ℝ) ξ ξ).prodMk (hasFDerivAt_id ξ)
  have hcomp := hf.comp ξ hj
  have he := congrArg (fun L : ℂ →L[ℝ] ℝ => L y) hcomp.fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, zero_apply,
    ContinuousLinearMap.id_apply] using he.symm

/-- A moving centre may approach the limiting interior point at any rate.
Strict two-point differentiability removes the displacement of that centre. -/
theorem regular_difference_quotient_tendsto {D : Domain} {ξ : ℂ}
    (hξ : ξ ∈ D.region) (η : ℝ → ℂ)
    (hη : Tendsto η (𝓝[>] 0) (𝓝 ξ)) (y : ℂ) :
    Tendsto (fun t : ℝ =>
      (regularLift D (η t) (η t + t • y) - regularLift D (η t) (η t)) / t)
      (𝓝[>] 0) (𝓝 ((fderiv ℝ (regularLift D ξ) ξ) y)) := by
  let L := fderiv ℝ (fun q : ℂ × ℂ => regularLift D q.1 q.2) (ξ, ξ)
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz : Tendsto (fun t : ℝ => η t + t • y) (𝓝[>] 0) (𝓝 ξ) := by
    simpa using hη.add (hi.smul_const y)
  have hpair : Tendsto (fun t : ℝ => ((η t, η t + t • y), (η t, η t)))
      (𝓝[>] 0) (𝓝 ((ξ, ξ), (ξ, ξ))) :=
    (hη.prodMk_nhds hz).prodMk_nhds (hη.prodMk_nhds hη)
  have hl : (fun t : ℝ => regularLift D (η t) (η t + t • y) -
      regularLift D (η t) (η t) - L (0, t • y)) =o[𝓝[>] 0]
      (fun t : ℝ => ((0 : ℂ), t • y)) := by
    simpa only [Function.comp_def, Prod.mk_sub_mk, sub_self, add_sub_cancel_left]
      using (regular_joint_hasStrictFDerivAt hξ).isLittleO.comp_tendsto hpair
  have ho : (fun t : ℝ => ((0 : ℂ), t • y)) =O[𝓝[>] 0] (fun t : ℝ => t) :=
    Asymptotics.isBigO_of_le' (𝓝[>] 0) (c := ‖y‖) (fun t => by
      calc
        ‖((0 : ℂ), t • y)‖ = ‖t • y‖ := by
          simp only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
        _ ≤ ‖y‖ * ‖t‖ := by rw [norm_smul, mul_comm])
  have ht := (hl.trans_isBigO ho).tendsto_div_nhds_zero
  have hlinear (t : ℝ) : L (0, t • y) = t * ((fderiv ℝ (regularLift D ξ) ξ) y) := by
    rw [show ((0 : ℂ), t • y) = t • ((0 : ℂ), y) by simp,
      map_smul, regular_joint_spatial_derivative hξ y]
    rfl
  have hf := ht.add_const ((fderiv ℝ (regularLift D ξ) ξ) y)
  simp only [zero_add] at hf
  apply hf.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [hlinear]
  field_simp [ne_of_gt hp]
  ring

/-- The affine physical point is eventually inside the actual moving ball. -/
theorem affine_eventually_mem {D : Domain} {ρ : ℝ} (hρ : 0 < ρ)
    (η : ℝ → ℂ) (hball : ∀ᶠ t : ℝ in 𝓝[>] 0, ball (η t) ρ ⊆ D.region)
    (y : ℂ) : ∀ᶠ t : ℝ in 𝓝[>] 0, η t + t • y ∈ D.region := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hn : Tendsto (fun t : ℝ => ‖t • y‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hi.smul_const y).norm
  filter_upwards [hball, hn.eventually (gt_mem_nhds hρ)] with t hb ht
  apply hb
  simpa [mem_ball, dist_eq_norm] using ht

/-- The proved quadratic full-closure error is uniformly negligible for all
centres having the same positive interior margin. -/
theorem error_quotient_tendsto_zero {D : Domain} {ρ : ℝ}
    (hρ : 0 < ρ) (η : ℝ → ℂ)
    (hball : ∀ᶠ t : ℝ in 𝓝[>] 0, ball (η t) ρ ⊆ D.region) (y : ℂ) :
    Tendsto (fun t : ℝ => error D (t ^ 2) (η t) (η t + t • y) / t)
      (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hb : Tendsto (fun t : ℝ => 2 * t / ρ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hi.const_mul (2 : ℝ)).div_const (ρ ^ 2))
  apply squeeze_zero_norm' _ hb
  filter_upwards [self_mem_nhdsWithin, hball, affine_eventually_mem hρ η hball y]
    with t ht hinside hz
  have hp : 0 < t := ht
  have he := (error_harmonic_bounds (sq_nonneg t) hρ
    (PDELibNextR37.InteriorGeometry.separated D hinside)).2
      (η t + t • y) (subset_closure hz)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg he.1 hp.le)]
  calc
    error D (t ^ 2) (η t) (η t + t • y) / t ≤ (2 * t ^ 2 / ρ ^ 2) / t :=
      div_le_div_of_nonneg_right he.2 hp.le
    _ = 2 * t / ρ ^ 2 := by field_simp

/-- Actual moving-centre exponent quotient, with no centre-speed restriction. -/
theorem exponent_quotient_tendsto {D : Domain} {ρ : ℝ} {ξ : ℂ}
    (hρ : 0 < ρ) (hξ : ξ ∈ D.region) (η : ℝ → ℂ)
    (hη : Tendsto η (𝓝[>] 0) (𝓝 ξ))
    (hball : ∀ᶠ t : ℝ in 𝓝[>] 0, ball (η t) ρ ⊆ D.region) (y : ℂ) :
    Tendsto (fun t : ℝ => exponent D (η t) t y / t)
      (𝓝[>] 0) (𝓝 ((fderiv ℝ (regularLift D ξ) ξ) y)) := by
  simpa only [exponent, add_div, add_zero] using
    (regular_difference_quotient_tendsto hξ η hη y).add
      (error_quotient_tendsto_zero hρ η hball y)

/-- The actual moving-centre exponent itself tends to zero. -/
theorem exponent_tendsto_zero {D : Domain} {ρ : ℝ} {ξ : ℂ}
    (hρ : 0 < ρ) (hξ : ξ ∈ D.region) (η : ℝ → ℂ)
    (hη : Tendsto η (𝓝[>] 0) (𝓝 ξ))
    (hball : ∀ᶠ t : ℝ in 𝓝[>] 0, ball (η t) ρ ⊆ D.region) (y : ℂ) :
    Tendsto (fun t : ℝ => exponent D (η t) t y) (𝓝[>] 0) (𝓝 0) := by
  have ht := (exponent_quotient_tendsto hρ hξ η hη hball y).mul
    (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_mul_cancel₀ _ (ne_of_gt ht)

/-- Actual moving matched density factor with its negative sign. -/
theorem one_sub_exp_quotient_tendsto {D : Domain} {ρ : ℝ} {ξ : ℂ}
    (hρ : 0 < ρ) (hξ : ξ ∈ D.region) (η : ℝ → ℂ)
    (hη : Tendsto η (𝓝[>] 0) (𝓝 ξ))
    (hball : ∀ᶠ t : ℝ in 𝓝[>] 0, ball (η t) ρ ⊆ D.region) (y : ℂ) :
    Tendsto (fun t : ℝ => (1 - Real.exp (exponent D (η t) t y)) / t)
      (𝓝[>] 0) (𝓝 (-((fderiv ℝ (regularLift D ξ) ξ) y))) :=
  exponential_quotient_limit (exponent_tendsto_zero hρ hξ η hη hball y)
    (exponent_quotient_tendsto hρ hξ η hη hball y)

end PDELibNextR56.MovingTaylor
