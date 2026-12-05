import PDELibNextR28.Bubble.EnergyLocal
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Actual Laplacian scaling of compact physical profiles

Original private PDELib R29 proofs by OpenAI Codex (contributor smooth_parameters_r29).
We reuse Mathlib's iterated derivative composition rules and the inherited
DifferentialGeometry Laplacian and compact support results with their original
authorship and license notices. The rescaled source below is an actual
Laplacian, not a supplied family with an assumed scale bound. Private research
use only. No concentration-uniform inverse estimate is asserted.
-/
noncomputable section
open Set InnerProductSpace
open scoped ContDiff
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR29.SmoothBubbleScaling

def rescale (δ : ℝ) (ξ : ℂ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  f (δ⁻¹ • (z-ξ))

theorem rescale_contDiff {f : ℂ → ℝ} {n : ℕ∞ω} (hf : ContDiff ℝ n f)
    (δ : ℝ) (ξ : ℂ) : ContDiff ℝ n (rescale δ ξ f) := by
  exact hf.comp ((contDiff_id.sub contDiff_const).const_smul δ⁻¹)

/-- The actual plane Laplacian has the exact inverse-square scaling. -/
theorem laplacian_rescale {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (δ : ℝ) (ξ z : ℂ) :
    Laplacian.laplacian (rescale δ ξ f) z =
      δ⁻¹^2 * Laplacian.laplacian f (δ⁻¹ • (z-ξ)) := by
  have hd : iteratedFDeriv ℝ 2 (rescale δ ξ f) z =
      δ⁻¹^2 • iteratedFDeriv ℝ 2 f (δ⁻¹ • (z-ξ)) := by
    change iteratedFDeriv ℝ 2 (fun x => (fun y => f (δ⁻¹ • y)) (x-ξ)) z = _
    calc
      _ = iteratedFDeriv ℝ 2 (fun y : ℂ => f (δ⁻¹ • y)) (z-ξ) :=
        iteratedFDeriv_comp_sub (𝕜:=ℝ) (f:=fun y : ℂ => f (δ⁻¹ • y)) 2 ξ z
      _ = _ := congrFun (iteratedFDeriv_comp_const_smul δ⁻¹ hf) (z-ξ)
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,hd,smul_apply,smul_eq_mul]
  ring

theorem source_rescale {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (δ : ℝ) (ξ z : ℂ) :
    -Laplacian.laplacian (rescale δ ξ f) z =
      δ⁻¹^2 * (-Laplacian.laplacian f (δ⁻¹ • (z-ξ))) := by
  rw [laplacian_rescale hf]
  ring

/-- A fixed compact C² profile has a genuine global bound for its actual source. -/
theorem exists_profile_source_bound {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0≤C ∧ ∀ z, ‖-Laplacian.laplacian f z‖≤C := by
  have hs : HasCompactSupport (Laplacian.laplacian f) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset f)
  obtain ⟨C,hC⟩ := (continuous_laplacian_complex hf).neg.bounded_above_of_compact_support hs.neg
  exact ⟨max C 0,le_max_right _ _,fun z => (hC z).trans (le_max_left _ _)⟩

/-- The inverse-square source bound is derived from a single fixed compact
profile. Its constant is independent of positive scale and moving centre. -/
theorem exists_uniform_scaled_source_bound {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0≤C ∧ ∀ (δ : ℝ) (ξ z : ℂ),
      ‖-Laplacian.laplacian (rescale δ ξ f) z‖≤C/δ^2 := by
  obtain ⟨C,hC,hbound⟩ := exists_profile_source_bound hf hc
  refine ⟨C,hC,fun δ ξ z => ?_⟩
  rw [source_rescale hf,norm_mul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ δ⁻¹^2*C := mul_le_mul_of_nonneg_left (hbound _) (sq_nonneg _)
    _ = C/δ^2 := by rw [inv_pow]; ring

end PDELibNextR29.SmoothBubbleScaling
