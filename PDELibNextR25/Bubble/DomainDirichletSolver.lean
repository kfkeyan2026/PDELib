import PDELibNextR25.Bubble.DomainPoissonOperator
import PDELibNextR25.Bubble.GeneralDomainWeakIdentification

/-!
# Actual full Dirichlet solver for continuous closure and boundary data

Original private PDELib R25 proofs by OpenAI Codex /extension_r25.
The actual closed-domain Poisson operator is combined with the inherited
actual R8 Perron harmonic extension. Source data live only on the compact
closure; arbitrary continuous boundary data live only on the true frontier.
Integration by parts proves the added harmonic term has zero weak source,
and the new proved weak identification determines arbitrary closed-continuous
candidates. No weak uniqueness, ambient source extension or inverse is supplied.
Nonzero boundary data do not give a globally continuous zero extension; only
closed-domain continuity is asserted. Inherited Mathlib, PDELib, Perron and
fixed DifferentialGeometry authorship retained; personal research use only.
-/
noncomputable section
open Set Metric MeasureTheory InnerProductSpace
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR25.DomainDirichletSolver
open PDELibNextR7.MovingProjection
open PDELibNextR22.SmoothWeakEquation

/-- The actual closed-domain solver, linear in the physical source and the
true frontier datum simultaneously. -/
def solver (D : Domain) :
    (C(closure D.region,ℝ) × C(frontier D.region,ℝ)) →L[ℝ] C(closure D.region,ℝ) :=
  (DomainPoissonOperator.poisson D).comp (ContinuousLinearMap.fst ℝ _ _)+
    (PDELibNextR8.HarmonicLift.operator D).comp (ContinuousLinearMap.snd ℝ _ _)

@[simp] theorem solver_apply (D : Domain) (f : C(closure D.region,ℝ))
    (g : C(frontier D.region,ℝ)) :
    solver D (f,g)=DomainPoissonOperator.poisson D f+PDELibNextR8.HarmonicLift.extend D g := rfl

/-- Ambient representative for testing inside the original domain. No ambient
continuity across a nonzero boundary trace is claimed. -/
def field (D : Domain) (f : C(closure D.region,ℝ))
    (g : C(frontier D.region,ℝ)) (x : ℂ) : ℝ :=
  DomainPoissonData.field D f x+lift D (PDELibNextR8.HarmonicLift.boundaryData D g) x

@[simp] theorem solver_on (D : Domain) (f : C(closure D.region,ℝ))
    (g : C(frontier D.region,ℝ)) (x : closure D.region) :
    solver D (f,g) x=field D f g x := rfl

theorem field_continuousOn (D : Domain) (f : C(closure D.region,ℝ))
    (g : C(frontier D.region,ℝ)) : ContinuousOn (field D f g) (closure D.region) :=
  (DomainPoissonData.field D f).continuous.continuousOn.add
    (lift_spec D (PDELibNextR8.HarmonicLift.boundaryData_continuous D g)).1.2

theorem field_trace (D : Domain) (f : C(closure D.region,ℝ))
    (g : C(frontier D.region,ℝ)) (x : frontier D.region) : field D f g x=g x := by
  unfold field
  rw [DomainPoissonData.field_boundary D f x.property,
    (lift_spec D (PDELibNextR8.HarmonicLift.boundaryData_continuous D g)).2 x.property,
    PDELibNextR8.HarmonicLift.boundaryData_apply,zero_add]

/-- The actual Perron background contributes zero to every compact C² weak
Laplacian test, by its proved local harmonicity and integration by parts. -/
theorem harmonic_pairing (D : Domain) (g : C(frontier D.region,ℝ))
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ⊆D.region) :
    (∫x : ℂ,lift D (PDELibNextR8.HarmonicLift.boundaryData D g) x*
      Laplacian.laplacian φ x)=0 := by
  have H := (lift_spec D (PDELibNextR8.HarmonicLift.boundaryData_continuous D g)).1
  have hp := integral_smul_laplacian_eq_integral_laplacian_smul (μ:=volume)
    hφ hc (fun x hx => (H.1 x (hs hx)).1)
  calc
    _ = ∫x : ℂ,φ x*Laplacian.laplacian
        (lift D (PDELibNextR8.HarmonicLift.boundaryData D g)) x := by
      simpa only [smul_eq_mul,mul_comm] using hp.symm
    _ = ∫_x : ℂ,(0:ℝ) := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : φ x=0
      · simp [hx]
      · rw [(H.1 x (hs (subset_tsupport φ hx))).2.self_of_nhds]
        simp
    _ = 0 := integral_zero _ _

/-- The exact original-domain Poisson equation for arbitrary continuous
closure source and continuous original boundary data. -/
theorem field_weak_pairing (D : Domain) (f : C(closure D.region,ℝ))
    (g : C(frontier D.region,ℝ)) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ⊆D.region) :
    (∫x : ℂ,field D f g x*Laplacian.laplacian φ x)=
      ∫x : ℂ,(-DomainPoissonData.source D f x)*φ x := by
  have hΔ : Continuous (Laplacian.laplacian φ) :=
    PDELibNextR14.PhysicalWeakGeometry.laplacian_continuous hφ
  have hΔc : HasCompactSupport (Laplacian.laplacian φ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset φ)
  have hΔs := (tsupport_laplacian_subset φ).trans hs
  have iu := pairing_integrable D.isOpen (DomainPoissonData.field D f).continuous.continuousOn
    hΔ hΔc hΔs
  have ih := pairing_integrable D.isOpen
    ((lift_spec D (PDELibNextR8.HarmonicLift.boundaryData_continuous D g)).1.2.mono subset_closure)
    hΔ hΔc hΔs
  simp only [field,add_mul]
  rw [integral_add iu ih,harmonic_pairing D g hφ hc hs,add_zero]
  exact DomainPoissonData.field_weak_pairing D f hφ hc hs

theorem field_smooth_weak (D : Domain) (f : C(closure D.region,ℝ))
    (g : C(frontier D.region,ℝ)) :
    SmoothWeakOn D.region (field D f g) (fun _=>0)
      (fun x=>-DomainPoissonData.source D f x) := by
  intro φ hφ hc hs
  simpa only [PDELibNextR15.WeakRemovableBasic.adjoint,zero_mul,add_zero] using
    field_weak_pairing D f g (hφ.of_le (by simp)) hc hs

/-- The candidate is specified only by physical continuity, actual trace and
original weak PDE. The constructed representation is not an input. -/
def Candidate (D : Domain) (f : C(closure D.region,ℝ))
    (g : C(frontier D.region,ℝ)) (u : ℂ → ℝ) : Prop :=
  ContinuousOn u (closure D.region) ∧
    (∀x : frontier D.region,u x=g x) ∧
    SmoothWeakOn D.region u (fun _=>0) (fun x=>-DomainPoissonData.source D f x)

theorem field_candidate (D : Domain) (f : C(closure D.region,ℝ))
    (g : C(frontier D.region,ℝ)) : Candidate D f g (field D f g) :=
  ⟨field_continuousOn D f g,field_trace D f g,field_smooth_weak D f g⟩

/-- Every genuine continuous weak candidate is the actual constructed field
on the whole original closure; values outside it remain irrelevant. -/
theorem identify (D : Domain) (f : C(closure D.region,ℝ))
    (g : C(frontier D.region,ℝ)) {u : ℂ → ℝ} (hu : Candidate D f g u) :
    EqOn u (field D f g) (closure D.region) := by
  apply GeneralDomainWeakIdentification.same_source D hu.1 (field_continuousOn D f g)
    hu.2.2 (field_smooth_weak D f g)
  intro x hx
  exact (hu.2.1 ⟨x,hx⟩).trans (field_trace D f g ⟨x,hx⟩).symm

theorem exists_unique_solution (D : Domain) (f : C(closure D.region,ℝ))
    (g : C(frontier D.region,ℝ)) :
    ∃u : ℂ → ℝ,Candidate D f g u ∧
      ∀v : ℂ → ℝ,Candidate D f g v → EqOn v u (closure D.region) :=
  ⟨field D f g,field_candidate D f g,fun _ hv => identify D f g hv⟩

/-- The maximum-principle constants of both actual solver components give
physical source/boundary control in the true closed-domain sup norm. -/
theorem norm_solver_apply_le (D : Domain) (f : C(closure D.region,ℝ))
    (g : C(frontier D.region,ℝ)) {R : ℝ}
    (hR : 0≤R) (hgeometry : ∀x∈closure D.region,‖x‖≤R) :
    ‖solver D (f,g)‖≤R^2/4*‖f‖+‖g‖ := by
  rw [solver_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ (PDELibNextR8.HarmonicLift.norm_extend_le D g))
  rw [DomainPoissonOperator.poisson_apply]
  convert DomainPoissonData.closedField_norm_le D f hR hgeometry using 1
  ring

/-- Two data pairs are compared in their own physical source and trace norms. -/
theorem stability (D : Domain) (f q : C(closure D.region,ℝ))
    (g h : C(frontier D.region,ℝ)) {R : ℝ}
    (hR : 0≤R) (hgeometry : ∀x∈closure D.region,‖x‖≤R) :
    ‖solver D (f,g)-solver D (q,h)‖≤R^2/4*‖f-q‖+‖g-h‖ := by
  rw [← map_sub]
  exact norm_solver_apply_le D (f-q) (g-h) hR hgeometry

/-- Norm of the actual product-space bounded linear Dirichlet solver. -/
theorem norm_solver_le (D : Domain) {R : ℝ}
    (hR : 0≤R) (hgeometry : ∀x∈closure D.region,‖x‖≤R) :
    ‖solver D‖≤R^2/4+1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  rintro ⟨f,g⟩
  have hf := norm_fst_le (f,g)
  have hg := norm_snd_le (f,g)
  have h := norm_solver_apply_le D f g hR hgeometry
  have hm := mul_le_mul_of_nonneg_left hf (show 0≤R^2/4 by positivity)
  nlinarith

end PDELibNextR25.DomainDirichletSolver
