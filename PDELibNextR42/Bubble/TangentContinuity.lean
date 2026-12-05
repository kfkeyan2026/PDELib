import PDELibNextR42.Bubble.TangentComparison
import PDELibNextR42.Bubble.SourceContinuity
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Operator-norm continuity of the actual physical tangent inverse

Original private PDELib R42 proofs by OpenAI Codex (contributor continuity_r42).
The actual resolvent comparison, with the original physical weighted source
norm, proves continuity of the inverse in the usual continuous-linear-map
operator norm at each fixed positive scale and centre. The constant converting
weighted and unweighted source norms is allowed to depend on that fixed scale.
A separate general one-dimensional calculus lemma turns a proved continuous
actual derivative into C1 regularity on an open parameter set. No inverse
continuity or derivative continuity is assumed in the final PDE application.
Inherited PDELib and Mathlib authors/licenses retained; personal research only.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace PDELibNextR42.TangentContinuity
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR36.SourceNorm
open TangentComparison SourceContinuity

local instance (D : Domain) : NormedAddCommGroup C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- Continuity in the genuine operator norm follows from the physical PDE
resolvent identity and the fixed-scale continuous source norm. The parameter
set need not be open for this within-set statement. -/
theorem continuousOn_solver (D : Domain) {δ C : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region)
    (hC : 0 ≤ C) (V : ℝ → C(closure D.region, ℝ))
    (T : ℝ → (C(closure D.region, ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ)))
    {I : Set ℝ} (hV : ContinuousOn V I)
    (hT : ∀ t ∈ I, SolverAt D hδ ξ hball (V t) C (T t)) :
    ContinuousOn T I := by
  intro x hx
  change Tendsto T (𝓝[I] x) (𝓝 (T x))
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm]
  have hN : Tendsto (fun t => sourceNorm D hδ ξ (V t - V x)) (𝓝[I] x) (𝓝 0) := by
    have H := (continuous_sourceNorm D hδ ξ).continuousAt.tendsto.comp
      ((hV x hx).tendsto.sub_const (V x))
    simpa only [Function.comp_def, sub_self, sourceNorm_zero] using H
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    (g := fun t => C * C * sourceNorm D hδ ξ (V t - V x) * weightBound D hδ ξ)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact opNorm_difference_bound D hδ ξ hball (V t) (V x) (T t) (T x)
      hC hC (weightBound_nonneg D hδ ξ) (sourceNorm_le_weightBound D hδ ξ)
      (hT t ht) (hT x hx)
  · simpa only [mul_zero, zero_mul] using (hN.const_mul (C * C)).mul_const (weightBound D hδ ξ)

/-- A genuine derivative that is continuous on an open real parameter set
makes the original Banach-valued function C1 there. This helper does not assert
continuity of a merely chosen derivative without proving that property. -/
theorem contDiffOn_one_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsOpen I) {w v : ℝ → E}
    (hw : ∀ x ∈ I, HasDerivAt w (v x) x) (hv : ContinuousOn v I) :
    ContDiffOn ℝ 1 w I := by
  apply (contDiffOn_one_iff_derivWithin hI.uniqueDiffOn).mpr
  refine ⟨fun x hx => (hw x hx).differentiableAt.differentiableWithinAt, ?_⟩
  apply hv.congr
  intro x hx
  exact (hw x hx).hasDerivWithinAt.derivWithin (hI.uniqueDiffOn x hx)

end PDELibNextR42.TangentContinuity
