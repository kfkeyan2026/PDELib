import PDELibNextR41.Bubble.BoundedResponseInverse
import PDELibNextR39.Bubble.DetunedDerivativeTools
import PDELibNextR36.Bubble.UniformComplementSolver

/-!
# A full physical complement inverse at a perturbed potential

Original private PDELib R41 proofs by OpenAI Codex /root. The source is an
arbitrary continuous function on the actual domain closure. The original
zero trace and three area moments, including all three physical multipliers,
are retained. The intermediate weighted smallness is discharged by the final
geometric theorem. This does not assert a zero of the nonlinear reduced map.
Inherited PDELib, Mathlib and DifferentialGeometry authors and licenses retained.
Personal research only; no publication or external transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR41.TangentSolver
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR26.JacobiOperator (IsJacobiSolution)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR36.SourceNorm
open PDELibNextR37.ActualComplementCorrection (field)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region, ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- Exact potential shift in the actual weak PDE, for every physical source. -/
theorem potential_shift_iff (D : Domain) (V W f u : C(closure D.region, ℝ)) :
    IsJacobiSolution D V (f + (W - V) * u) u ↔ IsJacobiSolution D W f u := by
  unfold IsJacobiSolution
  have he : f + (W - V) * u + V * u = f + W * u := by ring
  rw [he]

/-- A bounded linear solver at the perturbed potential. Its full state and
multiplier uniqueness is proved; neither a target inverse nor a target solution
is assumed. The source estimate is in the original concentrating weighted norm. -/
theorem exists_solver (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region)
    (C : ℝ) (hC : 0 < C) (V W : C(closure D.region, ℝ))
    (S : C(closure D.region, ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hS : ∀ f : C(closure D.region, ℝ),
      IsJacobiSolution D V (f + sourceOperator D hδ ξ (S f).2)
        (field D hδ ξ hball (S f).1) ∧
      ‖(S f).1‖ + ‖(S f).2‖ ≤ C * sourceNorm D hδ ξ f ∧
      ∀ (u : Complement D hδ ξ hball) (a : Fin 3 → ℝ),
        IsJacobiSolution D V (f + sourceOperator D hδ ξ a)
          (field D hδ ξ hball u) → (u, a) = S f)
    (hsmall : C * sourceNorm D hδ ξ (W - V) ≤ (1 / 2 : ℝ)) :
    ∃ T : C(closure D.region, ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ),
      ∀ f : C(closure D.region, ℝ),
        IsJacobiSolution D W (f + sourceOperator D hδ ξ (T f).2)
          (field D hδ ξ hball (T f).1) ∧
        ‖(T f).1‖ + ‖(T f).2‖ ≤ 2 * C * sourceNorm D hδ ξ f ∧
        ∀ (u : Complement D hδ ξ hball) (a : Fin 3 → ℝ),
          IsJacobiSolution D W (f + sourceOperator D hδ ξ a)
            (field D hδ ξ hball u) → (u, a) = T f := by
  let B : Complement D hδ ξ hball →L[ℝ] C(closure D.region, ℝ) :=
    ((ContinuousLinearMap.mul ℝ C(closure D.region, ℝ)) (W - V)).comp
      (PDELibNextR39.DetunedDerivativeTools.fieldCLM D hδ ξ hball)
  have hB (u : Complement D hδ ξ hball) :
      C * sourceNorm D hδ ξ (B u) ≤ (1 / 2 : ℝ) * ‖u‖ := by
    have H := PDELibNextR37.ClosedExponential.sourceNorm_mul_le D hδ ξ (W - V)
      (field D hδ ξ hball u)
    calc
      _ ≤ C * (sourceNorm D hδ ξ (W - V) * ‖u‖) :=
        mul_le_mul_of_nonneg_left H hC.le
      _ = (C * sourceNorm D hδ ξ (W - V)) * ‖u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  obtain ⟨T, heq, huniq, hbound⟩ := BoundedResponseInverse.exists_bounded_inverse
    S B (sourceNorm D hδ ξ) C hC.le (sourceNorm_add_le D hδ ξ)
    (fun f => (hS f).2.1) hB
  refine ⟨T, ?_⟩
  intro f
  refine ⟨?_, hbound f, ?_⟩
  · have H := (hS (f + B (T f).1)).1
    rw [← heq f] at H
    apply (potential_shift_iff D V W (f + sourceOperator D hδ ξ (T f).2)
      (field D hδ ξ hball (T f).1)).mp
    convert H using 1; simp only [B, ContinuousLinearMap.comp_apply,
      PDELibNextR39.DetunedDerivativeTools.fieldCLM_apply]
    ac_rfl
  · intro u a H
    apply huniq f u a
    apply (hS (f + B u)).2.2 u a
    have H' := (potential_shift_iff D V W (f + sourceOperator D hδ ξ a)
      (field D hδ ξ hball u)).mpr H
    convert H' using 1; simp only [B, ContinuousLinearMap.comp_apply,
      PDELibNextR39.DetunedDerivativeTools.fieldCLM_apply]
    ac_rfl

end PDELibNextR41.TangentSolver
