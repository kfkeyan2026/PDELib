import PDELibNextR29.Bubble.SmoothBubbleSource
import PDELibNextR28.Bubble.MomentJacobi
import PDELibNextR27.Bubble.CoupledJacobi

/-!
# Six actual source multipliers for a coupled Dirichlet system

Original private PDELib R29 proofs by OpenAI Codex /root. Each component has
its own positive scale and moving centre. The six sources are actual negative
Laplacians of the constructed smooth compact modes, with proved Poisson response.
The coupled coefficients are the four arbitrary continuous coefficients of R27,
including cross coupling. No diagonal, symmetric, smallness or nonresonance
hypothesis is imposed. This proves the physical augmentation and fixed-operator
Fredholm structure, not the concentrating coupled kernel, strong-indefinite
spectral splitting, sublinear estimates, or a nonlinear concentrating branch.
Preserve all inherited author/source notices. Personal research use only.
-/
noncomputable section
open Set Metric
namespace PDELibNextR29.CoupledSmoothAugmentation
open PDELibNextR7.MovingProjection
open PDELibNextR27.CoupledJacobi (Field State)
abbrev Amplitude := (Fin 3→ℝ) × (Fin 3→ℝ)

/-- Only physical scale/centre and the verified support containment are data. -/
structure BubbleData (D : Domain) where
  scale : ℝ
  positive : 0<scale
  center : ℂ
  interior : closedBall center (2*(scale*Real.exp 1))⊆D.region

local instance (D : Domain) : NormedAddCommGroup (Field D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (Field D) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (State D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (State D) := inferInstance

variable (D : Domain) (p q : BubbleData D)

def moments : State D →L[ℝ] Amplitude :=
  (PDELibNextR28.BubbleMomentDomain.moments D p.positive p.center p.interior).prodMap
    (PDELibNextR28.BubbleMomentDomain.moments D q.positive q.center q.interior)

def sectionOperator : Amplitude →L[ℝ] State D :=
  (SmoothBubbleDomain.sectionOperator D p.positive p.center).prodMap
    (SmoothBubbleDomain.sectionOperator D q.positive q.center)

def sourceOperator : Amplitude →L[ℝ] State D :=
  (SmoothBubbleSource.sourceOperator D p.positive p.center).prodMap
    (SmoothBubbleSource.sourceOperator D q.positive q.center)

theorem moments_section (c : Amplitude) :
    moments D p q (sectionOperator D p q c)=c :=
  Prod.ext (SmoothBubbleDomain.moments_section D p.positive p.center p.interior c.1)
    (SmoothBubbleDomain.moments_section D q.positive q.center q.interior c.2)

/-- The physical two-component Poisson response is derived componentwise. -/
theorem poisson_source (c : Amplitude) :
    PDELibNextR27.CoupledJacobi.source D (sourceOperator D p q c)=sectionOperator D p q c :=
  Prod.ext (SmoothBubbleSource.poisson_sourceOperator D p.positive p.center p.interior c.1)
    (SmoothBubbleSource.poisson_sourceOperator D q.positive q.center q.interior c.2)

theorem source_injective : Function.Injective (sourceOperator D p q) := by
  intro a b h
  have he := congrArg (fun f => moments D p q (PDELibNextR27.CoupledJacobi.source D f)) h
  simpa only [poisson_source,moments_section] using he

abbrev Complement := (moments D p q).ker
local instance : NormedAddCommGroup (Complement D p q) := inferInstance
local instance : NormedSpace ℝ (Complement D p q) := inferInstance

abbrev project : State D →L[ℝ] Complement D p q :=
  PDELibNextR28.MomentJacobi.project (E:=State D) (F:=Amplitude)
    (moments D p q) (sectionOperator D p q) (moments_section D p q)

def operator (a b c d : Field D) : Complement D p q →L[ℝ] Complement D p q :=
  PDELibNextR28.MomentJacobi.operator (E:=State D) (F:=Amplitude)
    (moments D p q) (sectionOperator D p q) (moments_section D p q)
    (PDELibNextR27.CoupledJacobi.potential D a b c d)

theorem isFredholm (a b c d : Field D) : (operator D p q a b c d).IsFredholm :=
  PDELibNextR28.MomentJacobi.isFredholm (E:=State D) (F:=Amplitude)
    (moments D p q) (sectionOperator D p q) (moments_section D p q)
    (PDELibNextR27.CoupledJacobi.potential D a b c d)
    (PDELibNextR27.CoupledJacobi.potential_compact D a b c d)

/-- Six actual weak-PDE source coefficients, not merely solution-field defects. -/
theorem projected_iff_augmented (a b c d : Field D) (f : State D)
    (u : Complement D p q) :
    operator D p q a b c d u=project D p q (PDELibNextR27.CoupledJacobi.source D f) ↔
      ∃ α : Amplitude, PDELibNextR27.CoupledJacobi.IsSolution D a b c d
        (f+sourceOperator D p q α) (u:State D) := by
  change PDELibNextR28.MomentJacobi.operator _ _ _ _ u =
    PDELibNextR28.MomentJacobi.project _ _ _ _ ↔ _
  rw [PDELibNextR28.MomentJacobi.equation_iff]
  apply exists_congr
  intro α
  rw [PDELibNextR27.CoupledJacobi.isSolution_iff,map_add,poisson_source]
  rfl

def multipliers (a b c d : Field D) (f u : State D) : Amplitude :=
  moments D p q (PDELibNextR27.CoupledJacobi.jacobi D a b c d u-
    PDELibNextR27.CoupledJacobi.source D f)

theorem multipliers_eq (a b c d : Field D) (f u : State D) (α : Amplitude)
    (hu : PDELibNextR27.CoupledJacobi.IsSolution D a b c d (f+sourceOperator D p q α) u) :
    multipliers D p q a b c d f u=α := by
  rw [PDELibNextR27.CoupledJacobi.isSolution_iff,map_add,poisson_source] at hu
  unfold multipliers
  rw [hu,add_sub_cancel_left,moments_section]

theorem multipliers_unique (a b c d : Field D) (f u : State D) (α β : Amplitude)
    (hα : PDELibNextR27.CoupledJacobi.IsSolution D a b c d (f+sourceOperator D p q α) u)
    (hβ : PDELibNextR27.CoupledJacobi.IsSolution D a b c d (f+sourceOperator D p q β) u) : α=β :=
  (multipliers_eq D p q a b c d f u α hα).symm.trans
    (multipliers_eq D p q a b c d f u β hβ)

/-- Vanishing of these six actual residual coefficients is still required to
recover the original unaugmented coupled PDE. It is not proved automatically. -/
theorem original_iff_projected_and_zero (a b c d : Field D) (f : State D)
    (u : Complement D p q) :
    PDELibNextR27.CoupledJacobi.IsSolution D a b c d f (u:State D) ↔
      operator D p q a b c d u=project D p q (PDELibNextR27.CoupledJacobi.source D f) ∧
      multipliers D p q a b c d f (u:State D)=0 := by
  constructor
  · intro hu
    refine ⟨(projected_iff_augmented D p q a b c d f u).mpr ⟨0,by simpa using hu⟩,?_⟩
    unfold multipliers
    rw [(PDELibNextR27.CoupledJacobi.isSolution_iff D a b c d f _).mp hu,sub_self,map_zero]
  · rintro ⟨hp,hm⟩
    obtain ⟨α,hα⟩ := (projected_iff_augmented D p q a b c d f u).mp hp
    have hz : α=0 := (multipliers_eq D p q a b c d f _ α hα).symm.trans hm
    simpa [hz] using hα

end PDELibNextR29.CoupledSmoothAugmentation
