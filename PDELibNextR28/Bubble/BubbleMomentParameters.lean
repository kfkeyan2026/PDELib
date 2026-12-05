import PDELibNextR28.Bubble.BubbleMomentModes
import PDELibNextR28.Bubble.BubbleMomentFunctional

/-!
# Genuine positive-scale parameter continuity of physical moment weights

Original private PDELib R28 proofs by OpenAI Codex (contributor moment_continuity_r28).
The moving annular weights are jointly continuous even at the moving centre:
there they vanish on an actual neighbourhood. Their compact-cutoff Jacobi basis
is jointly continuous as well. Curry into the compact closure function space
then gives continuity in the uniform norm, not merely pointwise continuity.
This is continuity at positive scale, not C1 regularity of the triangular
cutoff and not an estimate uniform as the concentration scale tends to zero.
Inherited PDELib and Mathlib authorship notices apply. Private research use.
-/
noncomputable section
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR28.BubbleMomentParameters
open PDELibNextR7.MovingProjection
open BubbleMomentModes
open PDELibNextR10.PhysicalOrthogonality (cutoffWeight logRadius)
open PDELibNextR10.PhysicalSupport
open PDELibNextR11.PhysicalTranslations (dipole dot)

abbrev PositiveParameter := {p : ℝ × ℂ // 0 < p.1}
abbrev Field (D : Domain) := C(closure D.region, ℝ)

/-- Joint continuity uses the genuine nonsingular rational expressions for all modes. -/
theorem jacobi_joint_continuous (i : Fin 3) :
    Continuous (fun q : PositiveParameter × ℂ => jacobi q.1.val.1 q.1.val.2 i q.2) := by
  have hd : Continuous (fun q : PositiveParameter × ℂ => q.1.val.1^2 +
      ‖q.2-q.1.val.2‖^2) := by fun_prop
  have hn (q : PositiveParameter × ℂ) : q.1.val.1^2+‖q.2-q.1.val.2‖^2 ≠ 0 := by
    have := q.1.property
    positivity
  fin_cases i
  · change Continuous (fun q : PositiveParameter × ℂ =>
      (‖q.2-q.1.val.2‖^2-q.1.val.1^2)/(q.1.val.1^2+‖q.2-q.1.val.2‖^2))
    exact (by fun_prop : Continuous (fun q : PositiveParameter × ℂ =>
      ‖q.2-q.1.val.2‖^2-q.1.val.1^2)).div hd hn
  · change Continuous (fun q : PositiveParameter × ℂ => jacobi q.1.val.1 q.1.val.2 1 q.2)
    have h : (fun q : PositiveParameter × ℂ => jacobi q.1.val.1 q.1.val.2 1 q.2) =
        (fun q => 2*q.1.val.1*dot 1 (q.2-q.1.val.2)/(q.1.val.1^2+‖q.2-q.1.val.2‖^2)) := by
      funext q
      exact PDELibNextR11.PhysicalJacobi.dipole_rational q.1.property 1 _
    rw [h]
    apply Continuous.div _ hd hn
    unfold dot
    fun_prop
  · change Continuous (fun q : PositiveParameter × ℂ => jacobi q.1.val.1 q.1.val.2 2 q.2)
    have h : (fun q : PositiveParameter × ℂ => jacobi q.1.val.1 q.1.val.2 2 q.2) =
        (fun q => 2*q.1.val.1*dot Complex.I (q.2-q.1.val.2)/(q.1.val.1^2+‖q.2-q.1.val.2‖^2)) := by
      funext q
      exact PDELibNextR11.PhysicalJacobi.dipole_rational q.1.property Complex.I _
    rw [h]
    apply Continuous.div _ hd hn
    unfold dot
    fun_prop

/-- At a moving centre the actual annular multiplier vanishes locally. -/
theorem cutoffWeight_joint_continuous :
    Continuous (fun q : PositiveParameter × ℂ => cutoffWeight q.1.val.1 (q.2-q.1.val.2)) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  have hr : Continuous (fun q : PositiveParameter × ℂ => ‖q.2-q.1.val.2‖) := by fun_prop
  have hd : Continuous (fun q : PositiveParameter × ℂ => q.1.val.1) := by fun_prop
  by_cases hz : q.2-q.1.val.2=0
  · apply (continuousAt_const : ContinuousAt (fun _ : PositiveParameter × ℂ => (0:ℝ)) q).congr_of_eventuallyEq
    have hlt : ‖q.2-q.1.val.2‖ < q.1.val.1 * Real.exp (-1) := by
      rw [hz,norm_zero]
      exact mul_pos q.1.property (Real.exp_pos _)
    filter_upwards [hr.continuousAt.eventually_lt (hd.mul_const (Real.exp (-1))).continuousAt hlt] with p hp
    exact cutoffWeight_inner p.1.property hp.le
  · have hn : ‖q.2-q.1.val.2‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hl : ContinuousAt (fun q : PositiveParameter × ℂ =>
        logRadius q.1.val.1 ‖q.2-q.1.val.2‖) q :=
      (hr.continuousAt.div hd.continuousAt q.1.property.ne').log
        (div_ne_zero hn q.1.property.ne')
    exact (PDELibNextR7.TranslationCutoff.cutoff_continuous.continuousAt.comp hl).div
      (hr.continuousAt.pow 2) (pow_ne_zero 2 hn)

theorem weight_joint_continuous (i : Fin 3) :
    Continuous (fun q : PositiveParameter × ℂ => weight q.1.val.1 q.1.val.2 i q.2) :=
  cutoffWeight_joint_continuous.mul (jacobi_joint_continuous i)

theorem cutoff_joint_continuous :
    Continuous (fun q : PositiveParameter × ℂ => cutoff q.1.val.1 q.1.val.2 q.2) := by
  have hd : Continuous (fun q : PositiveParameter × ℂ => q.1.val.1 * Real.exp 1) := by fun_prop
  have hr : Continuous (fun q : PositiveParameter × ℂ => ‖q.2-q.1.val.2‖) := by fun_prop
  exact continuous_const.max (continuous_const.min (((continuous_const.mul hd).sub hr).div hd
    (fun q => mul_ne_zero q.1.property.ne' (Real.exp_ne_zero _))))

theorem basis_joint_continuous (i : Fin 3) :
    Continuous (fun q : PositiveParameter × ℂ => basis q.1.val.1 q.1.val.2 i q.2) :=
  cutoff_joint_continuous.mul (jacobi_joint_continuous i)

def weightField (D : Domain) (p : PositiveParameter) (i : Fin 3) : Field D :=
  ⟨fun x => weight p.val.1 p.val.2 i x,
    (weight_continuous p.property p.val.2 i).comp continuous_subtype_val⟩

def basisField (D : Domain) (p : PositiveParameter) (i : Fin 3) : Field D :=
  ⟨fun x => basis p.val.1 p.val.2 i x,
    (basis_continuous p.property p.val.2 i).comp continuous_subtype_val⟩

/-- The actual weight moves continuously in the Banach uniform norm. -/
theorem weightField_continuous (D : Domain) (i : Fin 3) :
    Continuous (fun p : PositiveParameter => weightField D p i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : PositiveParameter × closure D.region => weight q.1.val.1 q.1.val.2 i q.2)
  have hm : Continuous (fun q : PositiveParameter × closure D.region => (q.1, (q.2 : ℂ))) := by fun_prop
  exact Continuous.comp (f := fun q : PositiveParameter × closure D.region =>
    (q.1, (q.2 : ℂ))) (weight_joint_continuous i) hm

/-- The compact interior basis moves continuously in the Banach uniform norm. -/
theorem basisField_continuous (D : Domain) (i : Fin 3) :
    Continuous (fun p : PositiveParameter => basisField D p i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : PositiveParameter × closure D.region => basis q.1.val.1 q.1.val.2 i q.2)
  have hm : Continuous (fun q : PositiveParameter × closure D.region => (q.1, (q.2 : ℂ))) := by fun_prop
  exact Continuous.comp (f := fun q : PositiveParameter × closure D.region =>
    (q.1, (q.2 : ℂ))) (basis_joint_continuous i) hm

end PDELibNextR28.BubbleMomentParameters
