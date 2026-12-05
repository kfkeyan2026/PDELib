import PDELibNextR7.Bubble.ProjectionWeightedResidual
import PDELibNextR34.Bubble.WeakRescaling
import PDELibNextR34.Bubble.WeakLimit

/-!
# The original physical source norm controls the actual blow-up source

Original private PDELib R35 proofs by OpenAI Codex (contributor barrier_r35).
The weight is exactly R7 MovingProjection.sourceWeight, without substitution
by a new norm. Its scaling identity gives both global and cubic-tail bounds
for the actual transformed source δ²F(ξ+δy). Vanishing original weighted
bounds imply the local boundedness and pointwise source convergence required
by the accepted R34 weak compactness and kernel-limit theorems.
Retain Mathlib, DifferentialGeometry and all inherited PDELib author notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace PDELibNextR35.SourceWeightBlowup
open PDELibNextR7.MovingProjection (sourceWeight sourceWeight_rescaled)
open PDELibNextR34.WeakRescaling (affine blowup)
open PDELibNextR34.WeakLimit (LocallyBounded locallyBounded_of_bound)

/-- The inherited physical weight in the actual R34 blow-up coordinates. -/
theorem weight_affine {δ : ℝ} (hδ : 0<δ) (ξ y : ℂ) :
    sourceWeight (δ^2) ξ (affine δ ξ y)=
      δ^2*(Real.sqrt (1+‖y‖^2))^3 := by
  simpa only [affine,Complex.real_smul] using sourceWeight_rescaled hδ ξ y

/-- Exact equality of original and transformed weighted source magnitudes. -/
theorem weighted_source_identity {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (F : ℂ → ℝ) (y : ℂ) :
    (Real.sqrt (1+‖y‖^2))^3*|δ^2*blowup δ ξ F y|=
      sourceWeight (δ^2) ξ (affine δ ξ y)*|F (affine δ ξ y)| := by
  rw [weight_affine hδ,abs_mul,abs_of_nonneg (sq_nonneg δ)]
  unfold blowup
  ring

private theorem weight_ge_one (y : ℂ) : 1≤(Real.sqrt (1+‖y‖^2))^3 := by
  have h : 1≤Real.sqrt (1+‖y‖^2) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ)≤1+‖y‖^2 by nlinarith [sq_nonneg ‖y‖])
  simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) h 3

private theorem radius_cube_le_weight (y : ℂ) : ‖y‖^3≤(Real.sqrt (1+‖y‖^2))^3 := by
  have h : ‖y‖≤Real.sqrt (1+‖y‖^2) := by
    calc
      _ = Real.sqrt (‖y‖^2) := (Real.sqrt_sq (norm_nonneg y)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  exact pow_le_pow_left₀ (norm_nonneg y) h 3

/-- A single original weighted estimate gives a scale-independent source bound. -/
theorem source_bound {δ M : ℝ} (hδ : 0<δ) (ξ : ℂ) (F : ℂ → ℝ) (y : ℂ)
    (hF : sourceWeight (δ^2) ξ (affine δ ξ y)*|F (affine δ ξ y)|≤M) :
    |δ^2*blowup δ ξ F y|≤M := by
  calc
    _ = 1*|δ^2*blowup δ ξ F y| := by ring
    _ ≤ (Real.sqrt (1+‖y‖^2))^3*|δ^2*blowup δ ξ F y| :=
      mul_le_mul_of_nonneg_right (weight_ge_one y) (abs_nonneg _)
    _ = _ := weighted_source_identity hδ ξ F y
    _ ≤ _ := hF

/-- The same original norm yields the cubic forcing decay used by the exterior
barrier; no independent far-field bound on the source is assumed. -/
theorem source_tail {δ M : ℝ} (hδ : 0<δ) (ξ : ℂ) (F : ℂ → ℝ) {y : ℂ}
    (hy : y≠0)
    (hF : sourceWeight (δ^2) ξ (affine δ ξ y)*|F (affine δ ξ y)|≤M) :
    |δ^2*blowup δ ξ F y|≤M/‖y‖^3 := by
  apply (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hy) 3)).mpr
  calc
    _ = ‖y‖^3*|δ^2*blowup δ ξ F y| := mul_comm _ _
    _ ≤ (Real.sqrt (1+‖y‖^2))^3*|δ^2*blowup δ ξ F y| :=
      mul_le_mul_of_nonneg_right (radius_cube_le_weight y) (abs_nonneg _)
    _ = _ := weighted_source_identity hδ ξ F y
    _ ≤ _ := hF

/-- Uniform weighted norms bounded by one give exactly R34's local source
boundedness premise, for arbitrary moving centres and positive scales. -/
theorem locallyBounded_source {δ M : ℕ → ℝ} {ξ : ℕ → ℂ} {F : ℕ → ℂ → ℝ}
    (hδ : ∀ n,0<δ n) (hM : ∀ n,M n≤1)
    (hF : ∀ n x,sourceWeight (δ n^2) (ξ n) x*|F n x|≤M n) :
    LocallyBounded (fun n y => δ n^2*blowup (δ n) (ξ n) (F n) y) := by
  apply locallyBounded_of_bound (by norm_num : (0:ℝ)≤1)
  intro n y
  exact (source_bound (hδ n) (ξ n) (F n) y (hF n _)).trans (hM n)

/-- Original weighted norms tending to zero force the actual rescaled source
to vanish at every fixed blow-up point. -/
theorem source_tendsto_zero {δ M : ℕ → ℝ} {ξ : ℕ → ℂ} {F : ℕ → ℂ → ℝ}
    (hδ : ∀ n,0<δ n) (tM : Tendsto M atTop (𝓝 0))
    (hF : ∀ n x,sourceWeight (δ n^2) (ξ n) x*|F n x|≤M n) (y : ℂ) :
    Tendsto (fun n => δ n^2*blowup (δ n) (ξ n) (F n) y) atTop (𝓝 0) := by
  apply squeeze_zero_norm _ tM
  intro n
  simpa only [Real.norm_eq_abs] using source_bound (hδ n) (ξ n) (F n) y (hF n _)

end PDELibNextR35.SourceWeightBlowup
