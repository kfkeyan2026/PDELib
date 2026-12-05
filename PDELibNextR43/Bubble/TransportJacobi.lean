import PDELibNextR29.Bubble.SmoothAugmentedJacobi

/-!
# Actual PDE defect under a change of physical moment complement

Original private PDELib R43 proofs by OpenAI Codex (contributor moving_pde_r43).
Subtracting the reference smooth physical section changes the original Jacobi
forcing by its actual negative Laplacian and potential term. These identities
use the proved R29 Poisson response of the genuine compact sources, not an
assumed source realization. The moment equation for transport is kept explicit
so the local chart can discharge it using its proved finite-dimensional inverse.
No moving right inverse, nonlinear parameter smoothness, or reduced zero is
assumed or asserted here. All inherited PDELib, Mathlib and DifferentialGeometry
authors, sources and licenses are retained. Personal research use only; no
publication, push or external transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR43.TransportJacobi
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR26.JacobiOperator
open PDELibNextR28.BubbleMomentDomain (moments)
open PDELibNextR29.SmoothBubbleDomain (sectionOperator)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)

/-- The Jacobi residual of the actual smooth section is its physical compact
source minus the potential applied to that section. -/
theorem section_jacobi (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region)
    (V : C(closure D.region, ℝ)) (a : Fin 3 → ℝ) :
    jacobi D V (sectionOperator D hδ ξ a) =
      poisson D (sourceOperator D hδ ξ a - V * sectionOperator D hδ ξ a) := by
  rw [map_sub, PDELibNextR29.SmoothBubbleSource.poisson_sourceOperator D hδ ξ hball]
  rfl

/-- Exact weak PDE equivalence for reference-section subtraction. -/
theorem transport_iff (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region)
    (V f u : C(closure D.region, ℝ)) (a : Fin 3 → ℝ) :
    IsJacobiSolution D V f u ↔
      IsJacobiSolution D V
        (f - sourceOperator D hδ ξ a + V * sectionOperator D hδ ξ a)
        (u - sectionOperator D hδ ξ a) := by
  rw [isJacobiSolution_iff, isJacobiSolution_iff, map_sub,
    section_jacobi D hδ ξ hball, map_sub, map_add, map_sub]
  constructor <;> intro h
  · rw [h]
    abel
  · linear_combination h

/-- If the potential also moves, its defect has sign V-W before subtraction
of the reference section. This is still the original weak PDE. -/
theorem transport_potential_iff (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region)
    (V W f u : C(closure D.region, ℝ)) (a : Fin 3 → ℝ) :
    IsJacobiSolution D V f u ↔
      IsJacobiSolution D W
        (f + (V-W)*u - sourceOperator D hδ ξ a + W * sectionOperator D hδ ξ a)
        (u - sectionOperator D hδ ξ a) := by
  rw [← transport_iff D hδ ξ hball]
  rw [isJacobiSolution_iff, isJacobiSolution_iff, jacobi_apply, jacobi_apply,
    potential_apply, potential_apply, map_add, sub_mul, map_sub]
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

/-- A finite-dimensional coefficient equation exactly cancels the target
physical moments; it is not replaced by an unrelated kernel condition. -/
theorem target_moments_zero (D : Domain) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (ξ η : ℂ) (hball : closedBall η (2 * (ε * Real.exp 1)) ⊆ D.region)
    (u : C(closure D.region, ℝ)) (a : Fin 3 → ℝ)
    (ha : moments D hε η hball (sectionOperator D hδ ξ a) = moments D hε η hball u) :
    moments D hε η hball (u - sectionOperator D hδ ξ a) = 0 := by
  rw [map_sub, ha, sub_self]

/-- The reference section is compactly supported inside the original domain,
so subtraction preserves the original boundary values exactly. -/
theorem transport_boundary (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (hball : closedBall ξ (2 * (δ * Real.exp 1)) ⊆ D.region)
    (u : C(closure D.region, ℝ)) (a : Fin 3 → ℝ) (x : frontier D.region) :
    (u - sectionOperator D hδ ξ a) ⟨x, frontier_subset_closure x.property⟩ =
      u ⟨x, frontier_subset_closure x.property⟩ := by
  have h := PDELibNextR29.SmoothBubbleDomain.section_mem_zeroTrace D hδ ξ hball a
  change PDELibNextR24.HarmonicSpatialDerivative.boundaryTrace D
    (sectionOperator D hδ ξ a) = 0 at h
  have hx := congrArg (fun g : C(frontier D.region, ℝ) => g x) h
  change sectionOperator D hδ ξ a ⟨x, frontier_subset_closure x.property⟩ = 0 at hx
  change u _ - sectionOperator D hδ ξ a _ = u _
  rw [hx, sub_zero]

/-- The actual physical section has the same scale-independent norm bound 3. -/
theorem transport_difference_bound (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (u : C(closure D.region, ℝ)) (a : Fin 3 → ℝ) :
    ‖(u - sectionOperator D hδ ξ a) - u‖ ≤ 3 * ‖a‖ := by
  have he : (u - sectionOperator D hδ ξ a) - u = -sectionOperator D hδ ξ a := by abel
  rw [he, norm_neg]
  exact (sectionOperator D hδ ξ).le_of_opNorm_le
    (PDELibNextR29.SmoothBubbleDomain.section_norm D hδ ξ) a

/-- Quantitative actual PDE defect. The norm of Q is the fixed-scale source
operator norm; this statement does not bound that norm uniformly as δ tends to zero. -/
theorem forcing_defect_bound (D : Domain) {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ)
    (V : C(closure D.region, ℝ)) (a : Fin 3 → ℝ) :
    ‖-sourceOperator D hδ ξ a + V * sectionOperator D hδ ξ a‖ ≤
      (‖sourceOperator D hδ ξ‖ + 3 * ‖V‖) * ‖a‖ := by
  calc
    _ ≤ ‖sourceOperator D hδ ξ a‖ + ‖V * sectionOperator D hδ ξ a‖ := by
      simpa only [norm_neg] using norm_add_le (-sourceOperator D hδ ξ a)
        (V * sectionOperator D hδ ξ a)
    _ ≤ ‖sourceOperator D hδ ξ‖ * ‖a‖ + ‖V‖ * (3 * ‖a‖) := by
      apply add_le_add ((sourceOperator D hδ ξ).le_opNorm a)
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        ((sectionOperator D hδ ξ).le_of_opNorm_le
          (PDELibNextR29.SmoothBubbleDomain.section_norm D hδ ξ) a) (norm_nonneg _))
    _ = _ := by ring

end PDELibNextR43.TransportJacobi
