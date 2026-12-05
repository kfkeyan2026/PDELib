import PDELibNextR25.Bubble.DomainPoissonData

/-!
# A common compact support for actual closed-domain extensions

Original private PDELib R26 proofs by OpenAI Codex /root, reconstructed after
workspace recovery. We reuse Mathlib's compact Urysohn construction and the
accepted R25 real Tietze extension. The cutoff depends only on the physical
domain, so bounded sets of sources have one common compact support. No
linearity or continuity of the chosen extension map is asserted. Actual
Poisson source locality removes the arbitrary ambient choice.
Retain all inherited PDELib / Mathlib authorship and notices. Private research
use only; no external publication or transmission.
-/
noncomputable section
open Set
namespace PDELibNextR26.DomainUniformExtension
open PDELibNextR7.MovingProjection

theorem exists_cutoff (D : Domain) :
    ∃ χ : C(ℂ,ℝ), (∀z∈closure D.region,χ z=1) ∧
      HasCompactSupport χ ∧ ∀z,0≤χ z ∧ χ z≤1 := by
  obtain ⟨χ,hχ,hχc,_,hχbound⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen D.compact
      isOpen_univ (subset_univ _)
  exact ⟨χ,hχ,hχc,hχbound⟩

def cutoff (D : Domain) : C(ℂ,ℝ) := Classical.choose (exists_cutoff D)

theorem cutoff_one (D : Domain) {z : ℂ} (hz : z∈closure D.region) :
    cutoff D z=1 := (Classical.choose_spec (exists_cutoff D)).1 z hz

theorem cutoff_compact (D : Domain) : HasCompactSupport (cutoff D) :=
  (Classical.choose_spec (exists_cutoff D)).2.1

theorem cutoff_bounds (D : Domain) (z : ℂ) : 0≤cutoff D z ∧ cutoff D z≤1 :=
  (Classical.choose_spec (exists_cutoff D)).2.2 z

def carrier (D : Domain) : Set ℂ := tsupport (cutoff D)

theorem carrier_compact (D : Domain) : IsCompact (carrier D) := cutoff_compact D

theorem closure_subset_carrier (D : Domain) : closure D.region⊆carrier D := by
  intro z hz
  apply subset_tsupport (cutoff D)
  change cutoff D z≠0
  rw [cutoff_one D hz]
  exact one_ne_zero

def extend (D : Domain) (f : C(closure D.region,ℝ)) : C(ℂ,ℝ) :=
  cutoff D * PDELibNextR25.DomainContinuousExtension.extend D f

@[simp] theorem extend_apply (D : Domain) (f : C(closure D.region,ℝ))
    (z : closure D.region) : extend D f z=f z := by
  change cutoff D z * PDELibNextR25.DomainContinuousExtension.extend D f z=f z
  rw [cutoff_one D z.property,PDELibNextR25.DomainContinuousExtension.extend_apply,one_mul]

theorem extend_restrict (D : Domain) (f : C(closure D.region,ℝ)) :
    (extend D f).restrict (closure D.region)=f := by
  ext z
  exact extend_apply D f z

theorem extend_tsupport (D : Domain) (f : C(closure D.region,ℝ)) :
    tsupport (extend D f)⊆carrier D :=
  tsupport_mul_subset_left

theorem extend_compact (D : Domain) (f : C(closure D.region,ℝ)) :
    HasCompactSupport (extend D f) := (cutoff_compact D).mul_right

theorem extend_norm_le (D : Domain) (f : C(closure D.region,ℝ)) (z : ℂ) :
    ‖extend D f z‖≤‖f‖ := by
  change ‖cutoff D z * PDELibNextR25.DomainContinuousExtension.extend D f z‖≤‖f‖
  rw [norm_mul,Real.norm_of_nonneg (cutoff_bounds D z).1]
  exact (mul_le_mul_of_nonneg_right (cutoff_bounds D z).2 (norm_nonneg _)).trans
    (by simpa only [one_mul] using
      PDELibNextR25.DomainContinuousExtension.extend_norm_le D f z)

theorem extend_zero_off (D : Domain) (f : C(closure D.region,ℝ))
    {z : ℂ} (hz : z∉carrier D) : extend D f z=0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hz (extend_tsupport D f h))

theorem bounded_family (D : Domain) {M : ℝ} (f : C(closure D.region,ℝ))
    (hf : ‖f‖≤M) :
    tsupport (extend D f)⊆carrier D ∧ ∀z,‖extend D f z‖≤M :=
  ⟨extend_tsupport D f,fun z => (extend_norm_le D f z).trans hf⟩

theorem poisson_choice_independent (D : Domain) (f : C(closure D.region,ℝ)) :
    PDELibNextR25.DomainPoissonData.field D f=
      PDELibNextR24.GeneralDomainContinuousPoisson.solution D
        (extend_compact D f) (extend D f).continuous :=
  PDELibNextR25.DomainPoissonData.field_eq_of_extension D f
    (extend_compact D f) (extend D f).continuous (extend_apply D f)

end PDELibNextR26.DomainUniformExtension
