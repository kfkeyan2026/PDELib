module

public import PDELib.External.OpenAI.Analysis.PDE.Elliptic.Gaussian
public import PDELib.External.DifferentialGeometry.Analysis.Integration.Integral.Laplacian
public import PDELib.Elliptic.GreenIdentity
public import Mathlib.Tactic

/-! The critical Emden–Fowler equation on four-dimensional Euclidean space.
The positive solution is given explicitly; the weak equation is tested against
arbitrary compactly supported C² functions. -/
@[expose] public section
noncomputable section
open InnerProductSpace MeasureTheory
open PDELib.External.OpenAI.Analysis.PDE.Elliptic
namespace PDELib.Examples.EmdenFowler
abbrev Space := EuclideanSpace ℝ (Fin 4)

def profile (x : Space) : ℝ := (1 + ‖x‖ ^ 2)⁻¹

theorem profile_pos (x : Space) : 0 < profile x := by unfold profile; positivity

theorem profile_smooth : ContDiff ℝ ⊤ profile := by
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).inv (fun x => by positivity)

private theorem derivative (x : Space) :
    HasFDerivAt profile ((-2 * profile x ^ 2) • innerSL ℝ x) x := by
  have hd := (hasDerivAt_inv (by positivity : (1 + ‖x‖ ^ 2) ≠ 0)).comp_hasFDerivAt x
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_add (1 : ℝ))
  have he : (-((1 + ‖x‖ ^ 2) ^ 2)⁻¹ : ℝ) • ((2 : ℕ) • innerSL ℝ x) =
      (-2 * profile x ^ 2) • innerSL ℝ x := by
    ext v
    simp only [profile, smul_apply, smul_eq_mul, two_smul, add_apply, inv_pow]
    ring
  rwa [he] at hd

private theorem grad (x : Space) : gradient profile x = (-2 * profile x ^ 2) • x := by
  rw [gradient, (derivative x).fderiv]
  change (toDual ℝ Space).symm ((-2 * profile x ^ 2) • (toDual ℝ Space) x) = _
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply]

private theorem hessian (x : Space) : fderiv ℝ (gradient profile) x =
    (-2 * profile x ^ 2) • ContinuousLinearMap.id ℝ Space +
      (8 * profile x ^ 3) • rankOne ℝ x x := by
  rw [show gradient profile = fun y => (-2 * profile y ^ 2) • y from funext grad]
  have hd := (((derivative x).pow 2).const_mul (-2 : ℝ)).smul (hasFDerivAt_id x)
  change fderiv ℝ ((fun y => -2 * profile y ^ 2) • (id : Space → Space)) x = _
  rw [hd.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, rankOne_apply,
    smul_smul, innerSL_apply_apply, smul_eq_mul, id_eq, Nat.reduceSub, pow_one,
    two_nsmul]
  congr 2
  ring

theorem equation (x : Space) : -Laplacian.laplacian profile x = 8 * profile x ^ 3 := by
  have hs : ContDiff ℝ 2 profile := profile_smooth.of_le (by norm_num)
  rw [← trace_fderiv_gradient hs, hessian]
  have ht := trace_comp_scalar_id_rankOne (ContinuousLinearMap.id ℝ Space) x
    (-2 * profile x ^ 2) (8 * profile x ^ 3)
  rw [ContinuousLinearMap.id_comp] at ht
  rw [ht]
  have htr : (LinearMap.trace ℝ Space) (ContinuousLinearMap.id ℝ Space).toLinearMap = 4 := by
    change (LinearMap.trace ℝ Space) LinearMap.id = 4
    rw [LinearMap.trace_id, finrank_euclideanSpace_fin]
    norm_num
  simp only [htr,
    ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  unfold profile
  field_simp
  ring

/-- Positive normalized critical profile and its distributional weak formulation. -/
theorem exists_positive_weak :
    ∃ u : Space → ℝ, u 0 = 1 ∧ (∀ x, 0 < u x) ∧ ContDiff ℝ ⊤ u ∧
      ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∫ x, (-Laplacian.laplacian φ x) * u x) = ∫ x, φ x * (8 * u x ^ 3) := by
  refine ⟨profile, by simp [profile], profile_pos, profile_smooth, ?_⟩
  intro φ hφ hc
  have h := PDELib.External.DifferentialGeometry.Analysis.integral_smul_laplacian_eq_integral_laplacian_smul
    (μ := volume) (f := profile) hφ hc (fun _ _ => (profile_smooth.of_le (by norm_num)).contDiffAt)
  simp only [smul_eq_mul] at h
  simp_rw [← equation, mul_neg, neg_mul, integral_neg, h]
/-- The normalized profile also solves the usual first-order weak equation for all
compactly supported C¹ tests. -/
theorem exists_positive_energy_weak :
    ∃ u : Space → ℝ, u 0 = 1 ∧ (∀ x, 0 < u x) ∧ ContDiff ℝ ⊤ u ∧
      ∀ φ : Space → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        (∫ x, inner ℝ (gradient φ x) (gradient u x)) = ∫ x, φ x * (8 * u x ^ 3) := by
  refine ⟨profile, by simp [profile], profile_pos, profile_smooth, ?_⟩
  intro φ hφ hc
  have hs : ContDiff ℝ 2 profile := profile_smooth.of_le (by norm_num)
  simpa only [equation] using PDELib.Elliptic.GreenIdentity.gradient_laplacian (μ := volume) hφ hc hs
end PDELib.Examples.EmdenFowler
