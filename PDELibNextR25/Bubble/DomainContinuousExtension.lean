import PDELibNextR8.Bubble.HarmonicLift
import Mathlib.Topology.TietzeExtension

/-!
# Actual compact ambient extensions of closed-domain continuous sources

Original private PDELib R25 proofs by OpenAI Codex /extension_r25.
We directly reuse Mathlib's norm-preserving real Tietze interval extension and
compact Urysohn cutoff, with their original authorship and notices retained.
The source is given only on the actual compact domain closure. No ambient
extension is supplied as an assumption. The chosen extension is not asserted
to be linear; the actual Poisson source-locality theorem is what will remove
its arbitrary off-domain choices. Personal research use only; preserve all
inherited PDELib, Mathlib and fixed DifferentialGeometry acknowledgments.
-/
noncomputable section
open Set
namespace PDELibNextR25.DomainContinuousExtension
open PDELibNextR7.MovingProjection

/-- Real Tietze extension, multiplied by a genuine compact cutoff which equals
one on the entire closure, preserves the original physical sup-norm bound. -/
theorem exists_extension (D : Domain) (f : C(closure D.region,ℝ)) :
    ∃ F : C(ℂ,ℝ), F.restrict (closure D.region)=f ∧
      HasCompactSupport F ∧ ∀z,‖F z‖≤‖f‖ := by
  obtain ⟨G,hG,hGf⟩ := f.exists_restrict_eq_forall_mem_of_closed
    (t := Icc (-‖f‖) ‖f‖)
    (fun x => abs_le.mp (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x))
    (nonempty_Icc.mpr (by linarith [norm_nonneg f])) isClosed_closure
  obtain ⟨χ,hχ,hχc,_,hχbound⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen D.compact
      isOpen_univ (subset_univ _)
  refine ⟨χ*G,?_,?_,?_⟩
  · ext x
    change χ x*G x=f x
    have hGx : G x=f x := congrArg (fun F : C(closure D.region,ℝ) => F x) hGf
    rw [hχ x.property,hGx]
    simp
  · exact (show HasCompactSupport (χ : ℂ → ℝ) from hχc).mul_right
  · intro z
    change ‖χ z*G z‖≤‖f‖
    rw [norm_mul,Real.norm_of_nonneg (hχbound z).1]
    have hGnorm : ‖G z‖≤‖f‖ := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr (hG z)
    exact (mul_le_mul_of_nonneg_right (hχbound z).2 (norm_nonneg _)).trans
      (by simpa only [one_mul] using hGnorm)

/-- A fixed actual extension, selected from the proved Tietze/cutoff construction. -/
def extend (D : Domain) (f : C(closure D.region,ℝ)) : C(ℂ,ℝ) :=
  Classical.choose (exists_extension D f)

theorem extend_restrict (D : Domain) (f : C(closure D.region,ℝ)) :
    (extend D f).restrict (closure D.region)=f :=
  (Classical.choose_spec (exists_extension D f)).1

@[simp] theorem extend_apply (D : Domain) (f : C(closure D.region,ℝ))
    (x : closure D.region) : extend D f x=f x :=
  congrArg (fun F : C(closure D.region,ℝ) => F x) (extend_restrict D f)

theorem extend_compact (D : Domain) (f : C(closure D.region,ℝ)) :
    HasCompactSupport (extend D f) :=
  (Classical.choose_spec (exists_extension D f)).2.1

theorem extend_norm_le (D : Domain) (f : C(closure D.region,ℝ)) (z : ℂ) :
    ‖extend D f z‖≤‖f‖ :=
  (Classical.choose_spec (exists_extension D f)).2.2 z

/-- The global norm bound forces the chosen extension of zero to be zero. -/
@[simp] theorem extend_zero (D : Domain) : extend D 0=0 := by
  ext z
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa using extend_norm_le D 0 z) (norm_nonneg _)

end PDELibNextR25.DomainContinuousExtension
