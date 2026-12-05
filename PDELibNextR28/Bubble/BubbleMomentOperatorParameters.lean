import PDELibNextR28.Bubble.BubbleMomentParameters
import PDELibNextR28.Bubble.BubbleMomentParameterIntegral
import PDELibNextR28.Bubble.BubbleMomentProjection
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Operator-norm continuity of the actual moving three-moment splitting

Original private PDELib R28 proofs by OpenAI Codex (contributor moment_continuity_r28).
The normalised physical moments, their explicit compact basis section, and the
actual complementary projection depend continuously on positive scale and moving
centre. Moment continuity factors through the proved fixed-domain integral CLM
and genuine uniform-norm continuity of the annular weight; no continuity of a
chosen extension and no pointwise-to-operator-norm inference is assumed.
This does not prove a concentration-uniform Jacobi inverse or cutoff C1 regularity.
Preserve inherited PDELib and Mathlib author/source notices. Private research use.
-/
noncomputable section
open Set Metric
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR28.BubbleMomentOperatorParameters
open PDELibNextR7.MovingProjection
open BubbleMomentModes BubbleMomentDomain BubbleMomentParameters

/-- Positive scale and actual compact interior support inside the original domain. -/
abbrev AdmissibleParameter (D : Domain) :=
  {p : PositiveParameter // closedBall p.val.2 (2*(p.val.1*Real.exp 1)) ⊆ D.region}

/-- The physical moment functional is continuous in its operator norm. -/
theorem moment_continuous (D : Domain) (i : Fin 3) :
    Continuous (fun p : AdmissibleParameter D => moment D p.val.property
      p.val.val.2 p.property i) := by
  have hw : Continuous (fun p : AdmissibleParameter D => weightField D p.val i) :=
    Continuous.comp (f := fun p : AdmissibleParameter D => p.val)
      (weightField_continuous D i) continuous_subtype_val
  have hk := (BubbleMomentParameterIntegral.kernelOperator D).continuous.comp hw
  have h := hk.const_smul ((gram i)⁻¹)
  convert h using 1
  funext p
  unfold moment
  congr 1
  exact (BubbleMomentParameterIntegral.kernelOperator_eq_functional D
    (weight_continuous p.val.property p.val.val.2 i)
    (weight_compact p.val.property p.val.val.2 i)
    (weight_local D p.val.property p.val.val.2 p.property i)).symm

/-- All three actual moment coordinates vary together in operator norm. -/
theorem moments_continuous (D : Domain) :
    Continuous (fun p : AdmissibleParameter D => moments D p.val.property
      p.val.val.2 p.property) := by
  exact (ContinuousLinearMap.piEquivL ℝ (Field D) (fun _ : Fin 3 => ℝ)).continuous.comp
    (continuous_pi (moment_continuous D))

/-- The actual finite-rank section is operator-norm continuous at positive scale. -/
theorem section_continuous (D : Domain) :
    Continuous (fun p : PositiveParameter => sectionOperator D p.property p.val.2) := by
  unfold sectionOperator
  apply continuous_finsetSum
  intro i _
  exact ((ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) (Field D))
    (ContinuousLinearMap.proj i)).continuous.comp (basisField_continuous D i)

/-- Thus the actual complement projection is operator-norm continuous, with no
extra hypothesis that a supplied projection already varies continuously. -/
theorem projection_continuous (D : Domain) :
    Continuous (fun p : AdmissibleParameter D => BubbleMomentProjection.projection
      D p.val.property p.val.val.2 p.property) := by
  have hs : Continuous (fun p : AdmissibleParameter D =>
      sectionOperator D p.val.property p.val.val.2) :=
    Continuous.comp (f := fun p : AdmissibleParameter D => p.val)
      (section_continuous D) continuous_subtype_val
  exact continuous_const.sub (hs.clm_comp (moments_continuous D))

/-- The actual moments restricted to the original zero-trace space also vary
continuously in operator norm; the domain is fixed, not a moving kernel subtype. -/
theorem momentsZeroTrace_continuous (D : Domain) :
    Continuous (fun p : AdmissibleParameter D => momentsZeroTrace
      D p.val.property p.val.val.2 p.property) :=
  (moments_continuous D).clm_comp_const (PDELibNextR25.DomainPoissonOperator.zeroTrace D).subtypeL

end PDELibNextR28.BubbleMomentOperatorParameters
