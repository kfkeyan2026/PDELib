import PDELibNextR52.Bubble.CoefficientDerivativeBound
import PDELibNextR51.Bubble.MovingGeometryForcing

/-!
# Complete derivative forcing on the same actual nonlinear family

Original private PDELib R52 proofs by OpenAI Codex (contributor forcing_r52).
This is the original coefficient-density source plus the original moving
source modes and nonzero prescribed moments. The actual branch is restricted
to a smaller positive scale interval so its proved O(delta) correction bound
supplies the unit-ball hypothesis. No solution or forcing estimate is assumed.
The corrected field response and multiplier elimination remain distinct goals.
Retain inherited author and license notices. Personal research only.
-/
noncomputable section
open Set Metric
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR52.SameFamilyForcingBound
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR36.SourceNorm (sourceNorm)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR46.SelectedFamily (HasFamily AdmissibleSet)
open PDELibNextR49.GeometryChart (Coordinates coordinates)
open PDELibNextR50.SameFamilyWeakResponse (physicalSelection physicalResponse IsResponse)
open PDELibNextR51.MovingGeometryForcing (sourceTerm momentTerm forcingSize)
open CoefficientDerivativeBound (derivativeSource directionSize)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- All actual correction-derivative source terms, with original sign conventions. -/
def correctionSource (D : Domain) (q : Coordinates) (x : State D) (h : Coordinates) :
    C(closure D.region,ℝ) := derivativeSource D q x.1 h+sourceTerm D q x h

/-- Exact agreement with the accepted spatial weak-PDE source after adding
its unknown multiplier derivative. -/
theorem correctionSource_add_multiplier (D : Domain) (q : Coordinates)
    (x : State D) (h : Coordinates) (b : Fin 3 → ℝ) :
    correctionSource D q x h+PDELibNextR50.SourceDerivative.sourceOperator D q b =
      PDELibNextR50.ResponseWeakPDE.correctionSource D q x h b := rfl

/-- The complete source and nonzero original moment right side, before inversion. -/
def correctionForcingSize (D : Domain) (q : Coordinates) (hq : 0<q.1.1)
    (x : State D) (h : Coordinates) : ℝ :=
  sourceNorm D hq q.1.2 (correctionSource D q x h)+‖momentTerm D q x h‖

theorem correctionForcingSize_le (D : Domain) (q : Coordinates) (hq : 0<q.1.1)
    (x : State D) (h : Coordinates) :
    correctionForcingSize D q hq x h≤
      sourceNorm D hq q.1.2 (derivativeSource D q x.1 h)+forcingSize D q hq x h := by
  unfold correctionForcingSize correctionSource forcingSize
  have H := PDELibNextR36.SourceNorm.sourceNorm_add_le D hq q.1.2
    (derivativeSource D q x.1 h) (sourceTerm D q x h)
  linarith

/-- All forcing bounds apply to the same actual nonlinear state family.
The family, weak derivative equation and response uniqueness are conclusions. -/
theorem exists_same_family_bounded_forcing (D : Domain) {ρ M : ℝ}
    (hρ : 0<ρ) (hM : 0<M) :
    ∃ C K δ₀ : ℝ, 0<C ∧ 0<K ∧ 0<δ₀ ∧ ∃ s : Parameter D → State D,
      HasFamily D ρ M K δ₀ s ∧
      ContinuousOn s (AdmissibleSet D ρ M δ₀) ∧
      (∀ z∈AdmissibleSet D ρ M δ₀, ∀ x : State D,
        PDELibNextR45.PhysicalBranch.IsState D z x → ‖x.1‖≤K*z.1.val.val.1 → x=s z) ∧
      (∀ p∈AdmissibleSet D ρ M δ₀, ∀ h : Coordinates,
        correctionForcingSize D (coordinates D p) p.1.val.property (s p) h≤
          C*directionSize (coordinates D p) h) ∧
      ∀ p∈AdmissibleSet D ρ M δ₀, ball p.1.val.val.2 (2*ρ)⊆D.region →
        HasFDerivAt (physicalSelection D s p) (physicalResponse D s p) (coordinates D p) ∧
        ∀ h : Coordinates,
          IsResponse D p (s p) h (physicalResponse D s p h) ∧
          ∀ y : State D, IsResponse D p (s p) h y → y=physicalResponse D s p h := by
  obtain ⟨C₀,hC₀,hsource⟩ :=
    CoefficientDerivativeBound.exists_uniform_derivativeSource_bound D hρ hM.le
  obtain ⟨C₁,K,δ₁,hC₁,hK,hδ₁,s,hf,hc,hu,hgeom,hr⟩ :=
    PDELibNextR51.MovingGeometryForcing.exists_same_family_bounded_geometric_forcing D hρ hM
  let δ₀ := min δ₁ (min 1 (min (1/M) (1/K)))
  have hδ₀ : 0<δ₀ := by dsimp [δ₀]; positivity
  have hle : δ₀≤δ₁ := min_le_left _ _
  have hsub := PDELibNextR46.SelectedFamily.AdmissibleSet_mono D ρ M hle
  refine ⟨C₀+C₁*K,K,δ₀,by positivity,hK,hδ₀,s,hf.mono D hle,hc.mono hsub,
    fun z hz => hu z (hsub hz),?_,fun p hp => hr p (hsub hp)⟩
  intro p hp h
  have hp₁ := hsub hp
  have hδ1 : p.1.val.val.1≤1 :=
    hp.1.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδM : p.1.val.val.1≤1/M :=
    hp.1.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδK : p.1.val.val.1≤1/K :=
    hp.1.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hMδ : M*p.1.val.val.1≤1 := by
    have H := (le_div_iff₀ hM).mp hδM
    nlinarith
  have hKδ : K*p.1.val.val.1≤1 := by
    have H := (le_div_iff₀ hK).mp hδK
    nlinarith
  have hstate := (hf p hp₁).2.1
  have hu1 : ‖(s p).1‖≤1 := by nlinarith [norm_nonneg (s p).2]
  have H := hsource (coordinates D p) p.1.val.property hδ1 hMδ hp.2.1
    (hf p hp₁).1 (PDELibNextR46.PhysicalUniqueness.logLoad_bound D hp).le (s p).1 hu1 h
  have G := hgeom p hp₁ h
  have hdsize : ‖h.1‖≤directionSize (coordinates D p) h := by
    have hfrac : ‖h.1‖≤‖h.1‖/p.1.val.val.1 := by
      apply (le_div_iff₀ p.1.val.property).mpr
      nlinarith [norm_nonneg h.1]
    have hl : 0≤|h.2|/p.2 := div_nonneg (abs_nonneg _) (hf p hp₁).1.le
    change ‖h.1‖≤‖h.1‖/p.1.val.val.1+|h.2|/p.2
    linarith
  have G' := G.trans (mul_le_mul_of_nonneg_left hdsize (mul_nonneg hC₁.le hK.le))
  apply (correctionForcingSize_le D (coordinates D p) p.1.val.property (s p) h).trans
  calc
    _≤C₀*directionSize (coordinates D p) h+(C₁*K)*directionSize (coordinates D p) h :=
      add_le_add H G'
    _=(C₀+C₁*K)*directionSize (coordinates D p) h := by ring

end PDELibNextR52.SameFamilyForcingBound
