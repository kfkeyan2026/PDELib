import PDELibNextR25.Bubble.DomainContinuousExtension
import PDELibNextR24.Bubble.GeneralDomainContinuousBounds

/-!
# Actual zero-Dirichlet Poisson fields from continuous closure data

Original private PDELib R25 proofs by OpenAI Codex /root. The input is only a
continuous function on the actual domain closure. The proved Tietze/cutoff
extension feeds the actual R24 mollification/Banach-limit solver. Its choice
off the domain is removed by proved source locality. No ambient source or
solution operator is supplied by the caller. All inherited Mathlib, PDELib,
and fixed DifferentialGeometry author credits remain in force. Personal
research use only; no public distribution or external transmission.
-/
noncomputable section
open Set Metric MeasureTheory
open scoped BoundedContinuousFunction
namespace PDELibNextR25.DomainPoissonData
open PDELibNextR7.MovingProjection
open DomainContinuousExtension

/-- Physical source, evaluated on the closure and zero elsewhere. This raw
source need not be continuous across the boundary. Tests remain inside D. -/
def source (D : Domain) (f : C(closure D.region,ℝ)) (x : ℂ) : ℝ := by
  classical
  exact if hx : x∈closure D.region then f ⟨x,hx⟩ else 0

@[simp] theorem source_apply (D : Domain) (f : C(closure D.region,ℝ))
    (x : closure D.region) : source D f x=f x := by
  simp [source,x.property]

/-- The actual global continuous zero extension of the constructed solution. -/
def field (D : Domain) (f : C(closure D.region,ℝ)) : ℂ →ᵇ ℝ :=
  PDELibNextR24.GeneralDomainContinuousPoisson.solution D
    (extend_compact D f) (extend D f).continuous

/-- The same actual solution in the original closed-domain function space. -/
def closedField (D : Domain) (f : C(closure D.region,ℝ)) : C(closure D.region,ℝ) :=
  ⟨fun x => field D f x,(field D f).continuous.comp continuous_subtype_val⟩

@[simp] theorem closedField_apply (D : Domain) (f : C(closure D.region,ℝ))
    (x : closure D.region) : closedField D f x=field D f x := rfl

theorem field_boundary (D : Domain) (f : C(closure D.region,ℝ))
    {x : ℂ} (hx : x∈frontier D.region) : field D f x=0 :=
  PDELibNextR24.GeneralDomainContinuousPoisson.boundary D
    (extend_compact D f) (extend D f).continuous hx

theorem field_off (D : Domain) (f : C(closure D.region,ℝ))
    {x : ℂ} (hx : x∉closure D.region) : field D f x=0 :=
  PDELibNextR24.GeneralDomainContinuousPoisson.off D
    (extend_compact D f) (extend D f).continuous hx

theorem field_tsupport (D : Domain) (f : C(closure D.region,ℝ)) :
    tsupport (field D f : ℂ → ℝ)⊆closure D.region :=
  PDELibNextR24.GeneralDomainContinuousPoisson.solution_tsupport D
    (extend_compact D f) (extend D f).continuous

/-- An explicit bound depending on original physical geometry and source. -/
theorem field_norm_le (D : Domain) (f : C(closure D.region,ℝ)) {R : ℝ}
    (hR : 0≤R) (hgeometry : ∀x∈closure D.region,‖x‖≤R) :
    ‖field D f‖≤‖f‖*R^2/4 := by
  apply PDELibNextR24.GeneralDomainContinuousPoisson.norm_le D
    (extend_compact D f) (extend D f).continuous hR (norm_nonneg f) hgeometry
  intro x _
  simpa only [Real.norm_eq_abs] using extend_norm_le D f x

theorem closedField_norm_le (D : Domain) (f : C(closure D.region,ℝ)) {R : ℝ}
    (hR : 0≤R) (hgeometry : ∀x∈closure D.region,‖x‖≤R) :
    ‖closedField D f‖≤‖f‖*R^2/4 := by
  apply (ContinuousMap.norm_le _ (by positivity : 0≤‖f‖*R^2/4)).mpr
  intro x
  exact ((field D f).norm_coe_le_norm x).trans (field_norm_le D f hR hgeometry)

/-- All actual compact continuous ambient extensions produce this same field. -/
theorem field_eq_of_extension (D : Domain) (f : C(closure D.region,ℝ))
    {F : ℂ → ℝ} (hc : HasCompactSupport F) (hF : Continuous F)
    (he : ∀x : closure D.region,F x=f x) :
    field D f=PDELibNextR24.GeneralDomainContinuousPoisson.solution D hc hF := by
  apply PDELibNextR24.GeneralDomainContinuousPoisson.source_locality D
    (extend_compact D f) (extend D f).continuous hc hF
  intro x hx
  exact (extend_apply D f ⟨x,subset_closure hx⟩).trans (he ⟨x,subset_closure hx⟩).symm

/-- Chosen extension and physical source agree in every admissible pairing. -/
theorem source_pairing_eq (D : Domain) (f : C(closure D.region,ℝ))
    {φ : ℂ → ℝ} (hs : tsupport φ⊆D.region) :
    (∫x : ℂ,extend D f x*φ x)=∫x : ℂ,source D f x*φ x := by
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x∈closure D.region
  · rw [show extend D f x=f ⟨x,hx⟩ from extend_apply D f ⟨x,hx⟩,
      show source D f x=f ⟨x,hx⟩ from source_apply D f ⟨x,hx⟩]
  · have hz : φ x=0 := image_eq_zero_of_notMem_tsupport
      (fun ht => hx (subset_closure (hs ht)))
    simp [hz]

/-- Actual original-domain weak equation, stated using only the closure source. -/
theorem field_weak_pairing (D : Domain) (f : C(closure D.region,ℝ))
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hs : tsupport φ⊆D.region) :
    (∫x : ℂ,field D f x*Laplacian.laplacian φ x)=∫x : ℂ,(-source D f x)*φ x := by
  have H := PDELibNextR24.GeneralDomainContinuousPoisson.weak_pairing D
    (extend_compact D f) (extend D f).continuous hφ hφc hs
  change (∫x : ℂ,field D f x*Laplacian.laplacian φ x)=_ at H
  simp only [neg_mul,integral_neg] at H ⊢
  exact H.trans (congrArg Neg.neg (source_pairing_eq D f hs))

theorem field_smooth_weak (D : Domain) (f : C(closure D.region,ℝ)) :
    PDELibNextR22.SmoothWeakEquation.SmoothWeakOn D.region
      (field D f) (fun _ => 0) (fun x => -source D f x) := by
  intro φ hφ hφc hs
  simpa only [PDELibNextR15.WeakRemovableBasic.adjoint,zero_mul,add_zero] using
    field_weak_pairing D f (hφ.of_le (by simp)) hφc hs

/-- Nonzero physical pairing proves the constructed field is nonzero inside D. -/
theorem nonzero_of_pairing (D : Domain) (f : C(closure D.region,ℝ))
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hs : tsupport φ⊆D.region) (hpair : (∫x : ℂ,source D f x*φ x)≠0) :
    ∃x∈D.region,field D f x≠0 := by
  apply PDELibNextR24.GeneralDomainContinuousPoisson.nonzero_of_pairing D
    (extend_compact D f) (extend D f).continuous hφ hφc hs
  rw [source_pairing_eq D f hs]
  exact hpair

end PDELibNextR25.DomainPoissonData
