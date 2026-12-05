import PDELibNextR29.Bubble.SmoothBubbleSource
import PDELibNextR28.Bubble.BubbleMomentJacobi
import PDELibNextR28.Bubble.BubbleMomentProjection

/-!
# Physical augmented Jacobi equations with actual smooth compact sources

Original private PDELib R29 proofs by OpenAI Codex /root. The smooth section
and its actual sources are constructed in the sibling modules, including the
proved identity G_D(source c)=section c. This closes the source interpretation
missing for the C0 R28 section. It does not prove kernel triviality, a
concentration-uniform inverse, cancellation of multipliers, or a nonlinear
concentrating branch. The sources here are -Δ of the constructed smooth modes;
they are not silently identified with another conventional LS source family.
All inherited PDELib, Mathlib and DifferentialGeometry notices remain in force.
Personal research use only; no external publication or transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR29.SmoothAugmentedJacobi
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR26.JacobiOperator
open PDELibNextR28.BubbleMomentDomain (moments momentsZeroTrace)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

variable (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
  (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)

/-- The same actual zero-boundary, zero-moment space as R28. -/
abbrev Complement := (momentsZeroTrace D hδ ξ hball).ker

local instance : NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance : NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

abbrev project : zeroTrace D →L[ℝ] Complement D hδ ξ hball :=
  PDELibNextR28.MomentJacobi.project (E:=zeroTrace D) (F:=Fin 3→ℝ)
    (momentsZeroTrace D hδ ξ hball) (SmoothBubbleDomain.sectionZeroTrace D hδ ξ hball)
    (SmoothBubbleDomain.momentsZeroTrace_section D hδ ξ hball)

/-- Projection using the section whose actual Poisson source is proved. -/
def operator (V : C(closure D.region,ℝ)) :
    Complement D hδ ξ hball →L[ℝ] Complement D hδ ξ hball :=
  PDELibNextR28.MomentJacobi.operator (E:=zeroTrace D) (F:=Fin 3→ℝ)
    (momentsZeroTrace D hδ ξ hball) (SmoothBubbleDomain.sectionZeroTrace D hδ ξ hball)
    (SmoothBubbleDomain.momentsZeroTrace_section D hδ ξ hball)
    (PDELibNextR28.BubbleMomentJacobi.zeroPotential D V)

theorem isFredholm (V : C(closure D.region,ℝ)) :
    (operator D hδ ξ hball V).IsFredholm :=
  PDELibNextR28.MomentJacobi.isFredholm (E:=zeroTrace D) (F:=Fin 3→ℝ)
    (momentsZeroTrace D hδ ξ hball) (SmoothBubbleDomain.sectionZeroTrace D hδ ξ hball)
    (SmoothBubbleDomain.momentsZeroTrace_section D hδ ξ hball)
    (PDELibNextR28.BubbleMomentJacobi.zeroPotential D V)
    (PDELibNextR28.BubbleMomentJacobi.zeroPotential_compact D V)

/-- These are actual physical residual moments, not a supplied multiplier map. -/
def multipliers (V f u : C(closure D.region,ℝ)) : Fin 3→ℝ :=
  moments D hδ ξ hball (jacobi D V u-poisson D f)

/-- The field residual now has a proved interpretation as a genuine PDE source. -/
theorem projected_iff_augmented (V f : C(closure D.region,ℝ))
    (u : Complement D hδ ξ hball) :
    operator D hδ ξ hball V u = project D hδ ξ hball (poissonZeroTrace D f) ↔
      ∃ c : Fin 3→ℝ, IsJacobiSolution D V
        (f+SmoothBubbleSource.sourceOperator D hδ ξ c)
        ((u:zeroTrace D):C(closure D.region,ℝ)) := by
  change PDELibNextR28.MomentJacobi.operator _ _ _ _ u =
    PDELibNextR28.MomentJacobi.project _ _ _ _ ↔ _
  rw [PDELibNextR28.MomentJacobi.equation_iff]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,?_⟩
    rw [isJacobiSolution_iff,map_add,SmoothBubbleSource.poisson_sourceOperator D hδ ξ hball]
    exact congrArg Subtype.val hc
  · rintro ⟨c,hc⟩
    rw [isJacobiSolution_iff,map_add,SmoothBubbleSource.poisson_sourceOperator D hδ ξ hball] at hc
    exact ⟨c,Subtype.ext hc⟩

/-- Any genuine augmented weak solution determines its source coefficients. -/
theorem multipliers_eq (V f u : C(closure D.region,ℝ)) (c : Fin 3→ℝ)
    (hu : IsJacobiSolution D V (f+SmoothBubbleSource.sourceOperator D hδ ξ c) u) :
    multipliers D hδ ξ hball V f u=c := by
  rw [isJacobiSolution_iff,map_add,SmoothBubbleSource.poisson_sourceOperator D hδ ξ hball] at hu
  unfold multipliers
  rw [hu,add_sub_cancel_left,SmoothBubbleDomain.moments_section]

include hball in
theorem multipliers_unique (V f u : C(closure D.region,ℝ)) (a b : Fin 3→ℝ)
    (ha : IsJacobiSolution D V (f+SmoothBubbleSource.sourceOperator D hδ ξ a) u)
    (hb : IsJacobiSolution D V (f+SmoothBubbleSource.sourceOperator D hδ ξ b) u) : a=b :=
  (multipliers_eq D hδ ξ hball V f u a ha).symm.trans
    (multipliers_eq D hδ ξ hball V f u b hb)

/-- Solving the projected equation gives a unique physical source multiplier;
it does not assert that this multiplier is zero. -/
theorem projected_iff_existsUnique_augmented (V f : C(closure D.region,ℝ))
    (u : Complement D hδ ξ hball) :
    operator D hδ ξ hball V u = project D hδ ξ hball (poissonZeroTrace D f) ↔
      ∃! c : Fin 3→ℝ, IsJacobiSolution D V
        (f+SmoothBubbleSource.sourceOperator D hδ ξ c)
        ((u:zeroTrace D):C(closure D.region,ℝ)) := by
  rw [projected_iff_augmented]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,hc,fun a ha => multipliers_unique D hδ ξ hball V f _ a c ha hc⟩
  · intro h
    exact h.exists

/-- Actual coefficient control inherits the scale-independent physical moment bound. -/
theorem multipliers_norm (V f u : C(closure D.region,ℝ)) :
    ‖multipliers D hδ ξ hball V f u‖ ≤
      PDELibNextR28.BubbleMomentProjection.momentConstant * ‖jacobi D V u-poisson D f‖ :=
  (moments D hδ ξ hball).le_of_opNorm_le
    (PDELibNextR28.BubbleMomentProjection.moments_norm D hδ ξ hball) _

/-- For the same physical forcing, vanishing of the recovered coefficient is
exactly the remaining obligation for the unaugmented original PDE. -/
theorem original_iff_projected_and_zero (V f : C(closure D.region,ℝ))
    (u : Complement D hδ ξ hball) :
    IsJacobiSolution D V f ((u:zeroTrace D):C(closure D.region,ℝ)) ↔
      operator D hδ ξ hball V u = project D hδ ξ hball (poissonZeroTrace D f) ∧
      multipliers D hδ ξ hball V f ((u:zeroTrace D):C(closure D.region,ℝ))=0 := by
  constructor
  · intro hu
    refine ⟨(projected_iff_augmented D hδ ξ hball V f u).mpr ⟨0,by simpa using hu⟩,?_⟩
    unfold multipliers
    rw [(isJacobiSolution_iff D V f _).mp hu,sub_self,map_zero]
  · rintro ⟨hp,hm⟩
    obtain ⟨c,hc⟩ := (projected_iff_augmented D hδ ξ hball V f u).mp hp
    have hz : c=0 := (multipliers_eq D hδ ξ hball V f _ c hc).symm.trans hm
    simpa [hz] using hc

end PDELibNextR29.SmoothAugmentedJacobi
