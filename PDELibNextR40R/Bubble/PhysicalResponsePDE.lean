import PDELibNextR39.Bubble.DetunedDerivativePDE
import PDELibNextR37.Bubble.ClosedProjectedData

/-!
# Actual PDE for differentiation with respect to the physical load

Original private PDELib R40R proofs by OpenAI Codex /root.
The scalar reparameterization divides the log-load response by the actual
positive load. The resulting forcing is exp(P+w), with no extra load factor.
This uses the accepted physical Poisson/Jacobi equation and its linearity.
All inherited PDELib, Mathlib and DifferentialGeometry authors and license
notices are retained. Personal research use only; no external publication.
-/
noncomputable section
open Set Metric
namespace PDELibNextR40R.PhysicalResponsePDE
open PDELibNextR7.MovingProjection
open PDELibNextR26.JacobiOperator
open PDELibNextR29.SmoothBubbleSource

theorem solution_smul (D : Domain) {V f u : C(closure D.region, ℝ)}
    (h : IsJacobiSolution D V f u) (t : ℝ) :
    IsJacobiSolution D V (t • f) (t • u) := by
  rw [isJacobiSolution_iff] at h ⊢
  simpa only [map_smul] using congrArg (fun z => t • z) h

/-- The genuine exponential of the projected bubble plus the correction. -/
def expTotal (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0 < δ) (hd : 0 < d) (hsep : Separated D d ξ)
    (u : C(closure D.region, ℝ)) : C(closure D.region, ℝ) :=
  PDELibNextR38.DetunedStability.expMap D
    (PDELibNextR37.ClosedProjectedData.projectedMap D hδ hd hsep + u)

@[simp] theorem expTotal_apply (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0 < δ) (hd : 0 < d) (hsep : Separated D d ξ)
    (u : C(closure D.region, ℝ)) (x : closure D.region) :
    expTotal D hδ hd hsep u x = Real.exp (projected D (δ ^ 2) ξ x + u x) := rfl

theorem parameterField_eq (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0 < δ) (hd : 0 < d) (hsep : Separated D d ξ)
    (σ : ℝ) (u : C(closure D.region, ℝ)) :
    PDELibNextR39.DetunedSourceCalculus.parameterField D hδ hd hsep σ u =
      PDELibNextR38.DetunedData.load D δ ξ σ • expTotal D hδ hd hsep u := by
  ext x
  exact PDELibNextR39.DetunedDerivativePDE.parameterField_apply D hδ hd hsep σ u x

/-- Scaling an actual log-load response yields the physical-load response.
The coefficient vector is scaled with the field, preserving the original Q's. -/
theorem physical_response (D : Domain) {δ ℓ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hℓ : 0 < ℓ) (E v : C(closure D.region, ℝ)) (a : Fin 3 → ℝ)
    (h : IsJacobiSolution D (ℓ • E) (ℓ • E + sourceOperator D hδ ξ a) v) :
    IsJacobiSolution D (ℓ • E)
      (E + sourceOperator D hδ ξ ((1 / ℓ) • a)) ((1 / ℓ) • v) := by
  have hs := solution_smul D h (1 / ℓ)
  simpa only [smul_add, ← map_smul, smul_smul, one_div, inv_mul_cancel₀ hℓ.ne',
    one_smul] using hs

end PDELibNextR40R.PhysicalResponsePDE
