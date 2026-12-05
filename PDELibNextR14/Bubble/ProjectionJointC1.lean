import PDELibNextR14.Bubble.ProjectionJoint
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Joint C¹ regularity of the actual harmonic bubble correction

Original private PDELib R14 proofs by OpenAI Codex, 2026. Compactness of the
actual boundary turns the jointly continuous rational variation into continuity
in the boundary uniform norm; the constructed bounded Perron operator transports
it to the closed-domain norm. Finite-dimensionality of the real scale/centre
parameter space then gives continuity in operator norm. No assumed regularity
of the PDE solver is used. Inherited attribution and private scope are retained.
-/
noncomputable section
open Set Real Filter Topology InnerProductSpace
open scoped ContDiff
namespace PDELibNextR14.ProjectionJointC1
open PDELibNextR7.MovingProjection
open PDELibNextR8 HarmonicLift
open PDELibNextR13 ProjectionScale
open PDELibNextR14 ProjectionJointData ProjectionJoint

/-- The open joint parameter set with positive squared scale. -/
def parameterSet : Set (ℝ × ℂ) := {p | 0<p.1}

theorem parameterSet_isOpen : IsOpen parameterSet :=
  isOpen_lt continuous_const continuous_fst

theorem boundaryVariation_continuous (D : Domain) (h : ℝ × ℂ) :
    Continuous (fun p : parameterSet => boundaryVariation D p.property h) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : parameterSet × frontier D.region =>
    2*(h.1-2*inner ℝ (q.2.1-q.1.1.2) h.2)/(q.1.1.1+sqDist q.1.1.2 q.2.1))
  have hn : Continuous (fun q : parameterSet × frontier D.region =>
      2*(h.1-2*inner ℝ (q.2.1-q.1.1.2) h.2)) := by fun_prop
  have hd : Continuous (fun q : parameterSet × frontier D.region =>
      q.1.1.1+sqDist q.1.1.2 q.2.1) := by unfold sqDist; fun_prop
  exact hn.div hd (fun q => (denominator_pos q.1.property q.1.1.2 q.2.1).ne')

/-- True operator-norm continuity of the jointly varying harmonic derivative. -/
theorem derivativeMap_continuous (D : Domain) :
    Continuous (fun p : parameterSet => derivativeMap D p.property) := by
  apply continuous_clm_apply.mpr
  intro h
  exact (operator D).continuous.comp (boundaryVariation_continuous D h)

theorem fderiv_family_continuousOn (D : Domain) :
    ContinuousOn (fderiv ℝ (ProjectionJoint.family D)) parameterSet := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun p : parameterSet => fderiv ℝ (ProjectionJoint.family D) p)
  have he : (fun p : parameterSet => fderiv ℝ (ProjectionJoint.family D) p)=
      (fun p : parameterSet => derivativeMap D p.property) :=
    funext (fun p => (family_hasFDerivAt D p.property).fderiv)
  rw [he]
  exact derivativeMap_continuous D

/-- The same actual Perron correction is jointly C¹ in the whole closed-domain
uniform norm for simultaneous positive squared-scale and centre variation. -/
theorem family_contDiffOn (D : Domain) :
    ContDiffOn ℝ 1 (ProjectionJoint.family D) parameterSet := by
  have H : ContDiffOn ℝ ((0:ℕ∞ω)+1) (ProjectionJoint.family D) parameterSet := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen parameterSet_isOpen).mpr
    refine ⟨fun p hp => (family_hasFDerivAt D hp).differentiableAt.differentiableWithinAt,
      by norm_num,?_⟩
    exact contDiffOn_zero.mpr (fderiv_family_continuousOn D)
  exact H

end PDELibNextR14.ProjectionJointC1
