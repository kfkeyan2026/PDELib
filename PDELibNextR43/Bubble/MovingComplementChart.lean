import PDELibNextR43.Bubble.KernelChart
import PDELibNextR43.Bubble.SmoothSectionContinuity
import PDELibNextR43.Bubble.TransportJacobi
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Local transport of the actual moving physical moment complement

Original private PDELib R43 proofs by OpenAI Codex /root. The original integral
moment maps and genuine compact smooth section give the finite block below.
Its local invertibility is proved from their already proved operator continuity.
The chart is an actual continuous linear equivalence of the original zero-trace
three-moment spaces, with explicit inverse and original Jacobi forcing defect.
No kernel equivalence, moving PDE inverse or parameter regularity is assumed.
This does not prove joint differentiability of the nonlinear correction or a
reduced zero. Fixed positive-scale neighbourhoods need not be uniform as scale
vanishes. All inherited PDELib, Mathlib and DifferentialGeometry credits and
licenses retained. Personal research only; no publication or external sending.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR43.MovingComplementChart
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR26.JacobiOperator
open PDELibNextR28.BubbleMomentOperatorParameters (AdmissibleParameter)
open PDELibNextR28.BubbleMomentDomain (momentsZeroTrace)
open PDELibNextR29.SmoothBubbleDomain (sectionZeroTrace sectionOperator)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR43.SmoothSectionContinuity (crossGram)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

abbrev momentMap (D : Domain) (p : AdmissibleParameter D) :=
  momentsZeroTrace D p.val.property p.val.val.2 p.property
abbrev smoothSection (D : Domain) (p : AdmissibleParameter D) :=
  sectionZeroTrace D p.val.property p.val.val.2 p.property
abbrev State (D : Domain) (p : AdmissibleParameter D) :=
  PDELibNextR29.SmoothAugmentedJacobi.Complement D p.val.property p.val.val.2 p.property

local instance (D : Domain) (p : AdmissibleParameter D) : NormedAddCommGroup (State D p) := inferInstance
local instance (D : Domain) (p : AdmissibleParameter D) : NormedSpace ℝ (State D p) := inferInstance

/-- This is the original geometric near-identity condition, locally proved below. -/
def Close (D : Domain) (p q : AdmissibleParameter D) : Prop :=
  ‖(1 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))-crossGram D p q‖<(1/2:ℝ)

theorem close_one (D : Domain) (p q : AdmissibleParameter D) (h : Close D p q) :
    ‖1-(momentMap D q).comp (smoothSection D p)‖<1 :=
  lt_trans h (by norm_num)

def block (D : Domain) (p q : AdmissibleParameter D) (h : Close D p q) :
    (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  KernelChart.nearBlock (momentMap D q) (smoothSection D p) (close_one D p q h)

@[simp] theorem block_apply (D : Domain) (p q : AdmissibleParameter D)
    (h : Close D p q) (a : Fin 3 → ℝ) :
    block D p q h a=momentMap D q (smoothSection D p a) :=
  KernelChart.nearBlock_apply _ _ _ a

/-- The reference right inverse is the proved section of the original three integrals. -/
theorem section_rightInverse (D : Domain) (p : AdmissibleParameter D) :
    Function.RightInverse (smoothSection D p) (momentMap D p) :=
  PDELibNextR29.SmoothBubbleDomain.momentsZeroTrace_section D
    p.val.property p.val.val.2 p.property

/-- Actual local chart, including both positive-scale and centre motion. -/
def transport (D : Domain) (p q : AdmissibleParameter D) (h : Close D p q) :
    State D p ≃L[ℝ] State D q :=
  KernelChart.nearChart (momentMap D p) (momentMap D q) (smoothSection D p)
    (section_rightInverse D p) (close_one D p q h)

/-- The finite coefficients are computed from the actual target moments. -/
def coefficient (D : Domain) (p q : AdmissibleParameter D) (h : Close D p q) :
    State D p →L[ℝ] (Fin 3 → ℝ) :=
  (block D p q h).symm.toContinuousLinearMap.comp
    ((momentMap D q).comp (momentMap D p).ker.subtypeL)

@[simp] theorem transport_val (D : Domain) (p q : AdmissibleParameter D)
    (h : Close D p q) (u : State D p) :
    (transport D p q h u : zeroTrace D) =
      (u:zeroTrace D)-smoothSection D p (coefficient D p q h u) := rfl

@[simp] theorem transport_symm_val (D : Domain) (p q : AdmissibleParameter D)
    (h : Close D p q) (v : State D q) :
    ((transport D p q h).symm v : zeroTrace D) =
      (v:zeroTrace D)-smoothSection D p (momentMap D p v) := rfl

@[simp] theorem transport_field (D : Domain) (p q : AdmissibleParameter D)
    (h : Close D p q) (u : State D p) :
    ((transport D p q h u : zeroTrace D) : C(closure D.region,ℝ)) =
      ((u:zeroTrace D):C(closure D.region,ℝ))-
        sectionOperator D p.val.property p.val.val.2 (coefficient D p q h u) := rfl

theorem coefficient_norm (D : Domain) (p q : AdmissibleParameter D)
    (h : Close D p q) (u : State D p) :
    ‖coefficient D p q h u‖≤2*‖momentMap D q-momentMap D p‖*‖u‖ := by
  have hi : ‖(block D p q h).symm.toContinuousLinearMap‖≤2 :=
    KernelChart.nearBlock_symm_norm_le_two _ _ (close_one D p q h) h.le
  have hu : momentMap D p (u:zeroTrace D)=0 := u.property
  have hm : momentMap D q (u:zeroTrace D)=
      (momentMap D q-momentMap D p) (u:zeroTrace D) := by simp [hu]
  change ‖(block D p q h).symm (momentMap D q u)‖≤_
  calc
    _ ≤ 2*‖momentMap D q u‖ :=
      (block D p q h).symm.toContinuousLinearMap.le_of_opNorm_le hi _
    _ ≤ 2*(‖momentMap D q-momentMap D p‖*‖u‖) := by
      rw [hm]
      exact mul_le_mul_of_nonneg_left ((momentMap D q-momentMap D p).le_opNorm _) (by norm_num)
    _ = _ := by ring

/-- Quantitative comparison in the same original zero-trace space. -/
theorem transport_defect_bound (D : Domain) (p q : AdmissibleParameter D)
    (h : Close D p q) (u : State D p) :
    ‖(transport D p q h u : zeroTrace D)-(u:zeroTrace D)‖≤
      6*‖momentMap D q-momentMap D p‖*‖u‖ := by
  rw [transport_val,sub_sub_cancel_left,norm_neg]
  calc
    _ ≤ 3*‖coefficient D p q h u‖ :=
      (smoothSection D p).le_of_opNorm_le
        (PDELibNextR29.SmoothBubbleDomain.sectionZeroTrace_norm D
          p.val.property p.val.val.2 p.property) _
    _ ≤ 3*(2*‖momentMap D q-momentMap D p‖*‖u‖) :=
      mul_le_mul_of_nonneg_left (coefficient_norm D p q h u) (by norm_num)
    _ = _ := by ring

/-- The original PDE is preserved with the explicitly computed physical defect. -/
theorem transport_pde_iff (D : Domain) (p q : AdmissibleParameter D)
    (h : Close D p q) (V W f : C(closure D.region,ℝ)) (u : State D p) :
    IsJacobiSolution D V f ((u:zeroTrace D):C(closure D.region,ℝ)) ↔
      IsJacobiSolution D W
        (f+(V-W)*((u:zeroTrace D):C(closure D.region,ℝ))-
          sourceOperator D p.val.property p.val.val.2 (coefficient D p q h u)+
          W*sectionOperator D p.val.property p.val.val.2 (coefficient D p q h u))
        ((transport D p q h u:zeroTrace D):C(closure D.region,ℝ)) := by
  rw [transport_field]
  exact TransportJacobi.transport_potential_iff D p.val.property p.val.val.2 p.property
    V W f _ _

/-- Parameters in the actual half-unit chart neighbourhood. -/
abbrev ChartParameter (D : Domain) (p : AdmissibleParameter D) :=
  {q : AdmissibleParameter D // Close D p q}

/-- View the moving chart in the fixed original zero-trace space. -/
def ambientTransport (D : Domain) (p : AdmissibleParameter D) (q : ChartParameter D p) :
    State D p →L[ℝ] zeroTrace D :=
  (momentMap D q.val).ker.subtypeL.comp (transport D p q.val q.property).toContinuousLinearMap

theorem block_inverse_eq (D : Domain) (p q : AdmissibleParameter D) (h : Close D p q) :
    (block D p q h).symm.toContinuousLinearMap=Ring.inverse (crossGram D p q) := by
  change (↑((Units.oneSub (1-crossGram D p q) (close_one D p q h))⁻¹) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) = _
  calc
    _ = Ring.inverse (↑(Units.oneSub (1-crossGram D p q) (close_one D p q h)) :
        (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :=
      (Ring.inverse_unit (Units.oneSub (1-crossGram D p q) (close_one D p q h))).symm
    _ = _ := by
      congr 1
      change 1-(1-crossGram D p q)=crossGram D p q
      abel

/-- The finite coefficient operator varies in its genuine operator norm. -/
theorem coefficient_continuous (D : Domain) (p : AdmissibleParameter D) :
    Continuous (fun q : ChartParameter D p => coefficient D p q.val q.property) := by
  have hpq : Continuous (fun q : ChartParameter D p => (p,q.val)) :=
    continuous_const.prodMk continuous_subtype_val
  have hc : Continuous (fun q : ChartParameter D p => crossGram D p q.val) :=
    Continuous.comp (f:=fun q : ChartParameter D p => (p,q.val))
      (SmoothSectionContinuity.crossGram_continuous D) hpq
  have hi : Continuous (fun q : ChartParameter D p => Ring.inverse (crossGram D p q.val)) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have hInv : ContinuousAt Ring.inverse (crossGram D p q.val) := by
      have hu : (↑(Units.oneSub (1-crossGram D p q.val)
          (close_one D p q.val q.property)) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) =
            crossGram D p q.val := by
        change 1-(1-crossGram D p q.val)=crossGram D p q.val
        abel
      rw [←hu]
      exact NormedRing.inverse_continuousAt _
    exact ContinuousAt.comp (f:=fun q : ChartParameter D p => crossGram D p q.val)
      (x:=q) hInv hc.continuousAt
  have hm := (PDELibNextR28.BubbleMomentOperatorParameters.momentsZeroTrace_continuous D).comp
    (continuous_subtype_val : Continuous (fun q : ChartParameter D p=>q.val))
  have H := (hi.clm_comp hm).clm_comp_const (momentMap D p).ker.subtypeL
  convert H using 1
  funext q
  unfold coefficient
  rw [block_inverse_eq]
  rfl

/-- The actual moving chart is continuous as a map into ambient operators;
no topology on a varying kernel type is silently assumed. -/
theorem ambientTransport_continuous (D : Domain) (p : AdmissibleParameter D) :
    Continuous (ambientTransport D p) := by
  have he : Continuous (fun _ : ChartParameter D p => smoothSection D p) := continuous_const
  have hk : Continuous (fun _ : ChartParameter D p => (momentMap D p).ker.subtypeL) :=
    continuous_const
  have H : Continuous (fun q : ChartParameter D p =>
      (momentMap D p).ker.subtypeL-(smoothSection D p).comp
        (coefficient D p q.val q.property)) :=
    hk.sub (Continuous.clm_comp (𝕜:=ℝ) (E:=State D p)
      (F:=Fin 3 → ℝ) (G:=zeroTrace D) he (coefficient_continuous D p))
  convert H using 1
  funext q
  apply ContinuousLinearMap.ext
  intro u
  exact transport_val D p q.val q.property u

/-- Every actual positive-scale interior parameter has a genuine chart neighbourhood. -/
theorem eventually_close (D : Domain) (p : AdmissibleParameter D) :
    ∀ᶠ q in 𝓝 p, Close D p q :=
  SmoothSectionContinuity.eventually_crossGram_half D p

/-- No target-space equivalence is assumed: it is produced near every actual parameter. -/
theorem eventually_equivalent (D : Domain) (p : AdmissibleParameter D) :
    ∀ᶠ q in 𝓝 p, Nonempty (State D p ≃L[ℝ] State D q) :=
  (eventually_close D p).mono (fun q h=>⟨transport D p q h⟩)

end PDELibNextR43.MovingComplementChart
