import PDELibNextR44.Bubble.PrescribedMoments
import PDELibNextR36.Bubble.SourceNormSynthesis

/-!
# Quantitative cost of restoring the original physical moments

Original private PDELib R52 proofs by OpenAI Codex /root. The actual source
shift f - Q m + V S m is controlled using the accepted original source weight,
the actual three source modes and their actual moment-restoring section. No
shifted-source bound is assumed. The solver estimate retains its explicit
SolverAt input; existing geometric solvers discharge that input separately.
Preserve inherited authors, provenance and licenses. Personal research only;
no publication or external transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR52.AdjustedSourceBound
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR36.SourceNorm
open PDELibNextR29.SmoothBubbleDomain (sectionOperator)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR42.TangentComparison (SolverAt)
open PDELibNextR44.PrescribedMoments (adjustedSource solver)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- The constant for the original source modes is uniform in all geometric data. -/
theorem exists_adjusted_source_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (D : Domain) (δ : ℝ) (hδ : 0<δ) (ξ : ℂ)
      (V f : C(closure D.region,ℝ)) (m : Fin 3 → ℝ),
      sourceNorm D hδ ξ (adjustedSource D hδ ξ V (f,m)) ≤
        sourceNorm D hδ ξ f+(C+3*sourceNorm D hδ ξ V)*‖m‖ := by
  obtain ⟨C,hC,hQ⟩ := PDELibNextR36.SourceNormSynthesis.exists_uniform_sourceOperator_bound
  refine ⟨C,hC,?_⟩
  intro D δ hδ ξ V f m
  have hs : ‖sectionOperator D hδ ξ m‖≤3*‖m‖ :=
    (sectionOperator D hδ ξ).le_of_opNorm_le
      (PDELibNextR29.SmoothBubbleDomain.section_norm D hδ ξ) m
  have hp := (PDELibNextR37.ClosedExponential.sourceNorm_mul_le D hδ ξ V _).trans
    (mul_le_mul_of_nonneg_left hs (sourceNorm_nonneg D hδ ξ V))
  have hsub : sourceNorm D hδ ξ (f-sourceOperator D hδ ξ m)≤
      sourceNorm D hδ ξ f+C*‖m‖ := by
    rw [sub_eq_add_neg]
    exact (sourceNorm_add_le D hδ ξ f _).trans
      (by simpa only [sourceNorm_neg] using
        (add_le_add (le_refl (sourceNorm D hδ ξ f)) (hQ D δ hδ ξ m)))
  calc
    _≤sourceNorm D hδ ξ (f-sourceOperator D hδ ξ m)+
        sourceNorm D hδ ξ (V*sectionOperator D hδ ξ m) := sourceNorm_add_le D hδ ξ _ _
    _≤(sourceNorm D hδ ξ f+C*‖m‖)+sourceNorm D hδ ξ V*(3*‖m‖) := add_le_add hsub hp
    _=sourceNorm D hδ ξ f+(C+3*sourceNorm D hδ ξ V)*‖m‖ := by ring

/-- The original prescribed-moment solver now has an estimate expressed in
the unshifted source and the actual potential norm. This is a quantitative
solver interface, not a new assumption of geometric invertibility. -/
theorem exists_prescribed_solver_bound :
    ∃ CQ : ℝ, 0≤CQ ∧ ∀ (D : Domain) (δ C : ℝ) (hδ : 0<δ) (_hC : 0≤C) (ξ : ℂ)
      (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
      (V : C(closure D.region,ℝ))
      (T : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ)),
      SolverAt D hδ ξ hball V C T →
      ∀ (f : C(closure D.region,ℝ)) (m : Fin 3 → ℝ),
      ‖(solver D hδ ξ hball V T (f,m)).1‖+‖(solver D hδ ξ hball V T (f,m)).2‖ ≤
        C*sourceNorm D hδ ξ f+(C*(CQ+3*sourceNorm D hδ ξ V)+3)*‖m‖ := by
  obtain ⟨CQ,hCQ,hbound⟩ := exists_adjusted_source_bound
  refine ⟨CQ,hCQ,?_⟩
  intro D δ C hδ hC ξ hball V T hT f m
  calc
    _≤C*sourceNorm D hδ ξ (adjustedSource D hδ ξ V (f,m))+3*‖m‖ :=
      PDELibNextR44.PrescribedMoments.solver_bound D hδ ξ hball V T hT f m
    _≤C*(sourceNorm D hδ ξ f+(CQ+3*sourceNorm D hδ ξ V)*‖m‖)+3*‖m‖ := by
      gcongr
      exact hbound D δ hδ ξ V f m
    _=C*sourceNorm D hδ ξ f+(C*(CQ+3*sourceNorm D hδ ξ V)+3)*‖m‖ := by ring

end PDELibNextR52.AdjustedSourceBound
