import PDELibNextR42.Bubble.TangentComparison
import PDELibNextR43.Bubble.TransportJacobi

/-!
# The actual augmented Dirichlet solver with prescribed physical moments

Original private PDELib R44 proofs by OpenAI Codex (contributor prescribed_r44).
The section and its genuine negative-Laplacian source are the accepted R29
physical constructions. The accepted all-source zero-moment solver is used
at a shifted source, so arbitrary prescribed original area moments are solved
without assuming a new inverse. Full state and multiplier uniqueness is proved.
The generic input SolverAt is discharged by the existing geometric solver in
downstream applications. No reduced multiplier zero or scale-uniform moving
estimate is asserted here. Retain all inherited PDELib, Mathlib and
DifferentialGeometry authors, source notices and licenses. Private research only.
-/
noncomputable section
open Set Metric
namespace PDELibNextR44.PrescribedMoments
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR26.JacobiOperator
open PDELibNextR28.BubbleMomentDomain (momentsZeroTrace)
open PDELibNextR29.SmoothBubbleDomain (sectionOperator sectionZeroTrace)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR37.ActualComplementCorrection (field)
open PDELibNextR42.TangentComparison (SolverAt)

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

/-- The physical source needed before restoring the requested moments. -/
def adjustedSource (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (V : C(closure D.region,ℝ)) :
    (C(closure D.region,ℝ) × (Fin 3 → ℝ)) →L[ℝ] C(closure D.region,ℝ) :=
  ContinuousLinearMap.fst ℝ _ _ -
    (sourceOperator D hδ ξ).comp (ContinuousLinearMap.snd ℝ _ _) +
    (((ContinuousLinearMap.mul ℝ C(closure D.region,ℝ)) V).comp
      (sectionOperator D hδ ξ)).comp (ContinuousLinearMap.snd ℝ _ _)

@[simp] theorem adjustedSource_apply (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (V f : C(closure D.region,ℝ)) (b : Fin 3 → ℝ) :
    adjustedSource D hδ ξ V (f,b)=
      f-sourceOperator D hδ ξ b+V*sectionOperator D hδ ξ b := rfl

/-- The state belongs to the original zero-boundary space. Its original moments
are prescribed by the second input, rather than replaced by different tests. -/
def solver (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V : C(closure D.region,ℝ))
    (T : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ)) :
    (C(closure D.region,ℝ) × (Fin 3 → ℝ)) →L[ℝ] (zeroTrace D × (Fin 3 → ℝ)) :=
  let R := T.comp (adjustedSource D hδ ξ V)
  let u := ((Complement D hδ ξ hball).subtypeL.comp
    ((ContinuousLinearMap.fst ℝ _ _).comp R)) +
    (sectionZeroTrace D hδ ξ hball).comp (ContinuousLinearMap.snd ℝ _ _)
  u.prod ((ContinuousLinearMap.snd ℝ _ _).comp R)

@[simp] theorem solver_apply (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V : C(closure D.region,ℝ))
    (T : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (f : C(closure D.region,ℝ)) (b : Fin 3 → ℝ) :
    solver D hδ ξ hball V T (f,b)=
      (((T (adjustedSource D hδ ξ V (f,b))).1 : zeroTrace D)+
        sectionZeroTrace D hδ ξ hball b,
       (T (adjustedSource D hδ ξ V (f,b))).2) := rfl

/-- Exact original weak PDE and all three original physical moments. -/
theorem solver_spec (D : Domain) {δ C : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V : C(closure D.region,ℝ))
    (T : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hT : SolverAt D hδ ξ hball V C T)
    (f : C(closure D.region,ℝ)) (b : Fin 3 → ℝ) :
    IsJacobiSolution D V (f+sourceOperator D hδ ξ (solver D hδ ξ hball V T (f,b)).2)
      ((solver D hδ ξ hball V T (f,b)).1 : C(closure D.region,ℝ)) ∧
    momentsZeroTrace D hδ ξ hball (solver D hδ ξ hball V T (f,b)).1=b := by
  let g := adjustedSource D hδ ξ V (f,b)
  have H := (hT g).1
  rw [isJacobiSolution_iff] at H
  constructor
  · rw [isJacobiSolution_iff]
    change jacobi D V (field D hδ ξ hball (T g).1+sectionOperator D hδ ξ b)=_
    rw [map_add, H, PDELibNextR43.TransportJacobi.section_jacobi D hδ ξ hball]
    rw [← map_add]
    congr 1
    change (f-sourceOperator D hδ ξ b+V*sectionOperator D hδ ξ b+
      sourceOperator D hδ ξ (T g).2)+
      (sourceOperator D hδ ξ b-V*sectionOperator D hδ ξ b)=_
    abel
  · change momentsZeroTrace D hδ ξ hball
      (((T g).1 : zeroTrace D)+sectionZeroTrace D hδ ξ hball b)=b
    rw [map_add, PDELibNextR29.SmoothBubbleDomain.momentsZeroTrace_section]
    have hm : momentsZeroTrace D hδ ξ hball ((T g).1 : zeroTrace D)=0 :=
      (T g).1.property
    rw [hm,zero_add]

/-- Uniqueness includes the physical multipliers, even for nonzero moments. -/
theorem solver_unique (D : Domain) {δ C : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V : C(closure D.region,ℝ))
    (T : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hT : SolverAt D hδ ξ hball V C T)
    (f : C(closure D.region,ℝ)) (b : Fin 3 → ℝ) (u : zeroTrace D) (a : Fin 3 → ℝ)
    (hu : IsJacobiSolution D V (f+sourceOperator D hδ ξ a) (u : C(closure D.region,ℝ)))
    (hM : momentsZeroTrace D hδ ξ hball u=b) :
    (u,a)=solver D hδ ξ hball V T (f,b) := by
  let v : Complement D hδ ξ hball := ⟨u-sectionZeroTrace D hδ ξ hball b, by
    change momentsZeroTrace D hδ ξ hball (u-sectionZeroTrace D hδ ξ hball b)=0
    rw [map_sub, hM, PDELibNextR29.SmoothBubbleDomain.momentsZeroTrace_section,sub_self]⟩
  have hv := (PDELibNextR43.TransportJacobi.transport_iff D hδ ξ hball V
    (f+sourceOperator D hδ ξ a) (u : C(closure D.region,ℝ)) b).mp hu
  have hv' : IsJacobiSolution D V
      (adjustedSource D hδ ξ V (f,b)+sourceOperator D hδ ξ a)
      (field D hδ ξ hball v) := by
    convert hv using 1
    · change (f-sourceOperator D hδ ξ b+V*sectionOperator D hδ ξ b)+
        sourceOperator D hδ ξ a=_
      abel
    · rfl
  have he := (hT (adjustedSource D hδ ξ V (f,b))).2.2 v a hv'
  rw [solver_apply, ← he]
  apply Prod.ext
  · change u=u-sectionZeroTrace D hδ ξ hball b+sectionZeroTrace D hδ ξ hball b
    abel
  · rfl

/-- The old weighted estimate is retained at the explicit shifted source. The
additional moment restoration costs at most 3 times the prescribed moment norm. -/
theorem solver_bound (D : Domain) {δ C : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (V : C(closure D.region,ℝ))
    (T : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hT : SolverAt D hδ ξ hball V C T)
    (f : C(closure D.region,ℝ)) (b : Fin 3 → ℝ) :
    ‖(solver D hδ ξ hball V T (f,b)).1‖+‖(solver D hδ ξ hball V T (f,b)).2‖ ≤
      C*PDELibNextR36.SourceNorm.sourceNorm D hδ ξ (adjustedSource D hδ ξ V (f,b))+
        3*‖b‖ := by
  let g := adjustedSource D hδ ξ V (f,b)
  have H := (hT g).2.1
  have he := (sectionZeroTrace D hδ ξ hball).le_of_opNorm_le
    (PDELibNextR29.SmoothBubbleDomain.sectionZeroTrace_norm D hδ ξ hball) b
  have hs := norm_add_le ((T g).1 : zeroTrace D) (sectionZeroTrace D hδ ξ hball b)
  change ‖((T g).1 : zeroTrace D)+sectionZeroTrace D hδ ξ hball b‖+‖(T g).2‖≤_
  change ‖((T g).1 : zeroTrace D)‖+‖(T g).2‖≤_ at H
  linarith

end PDELibNextR44.PrescribedMoments
