import PDELibNextR25.Bubble.DomainPoissonData
import PDELibNextR25.Bubble.GeneralDomainWeakIdentification

/-!
# Well-posedness of the original-domain weak Poisson problem for closure data

Original private PDELib R25 proofs by OpenAI Codex /poisson_algebra_r25.
An arbitrary candidate is assumed only continuous on the original closure,
with genuine zero boundary trace and the original compact-smooth-test PDE.
The proved weak harmonic maximum principle identifies it with the actual
closure-data construction. No ambient extension, classical differentiability,
inverse representation or fixed point is an input. Uniqueness is asserted on
the closure: arbitrary values outside the domain are intentionally irrelevant.
Physical source stability is inherited from the actual Banach-limit solver.
All PDELib, Mathlib and fixed DifferentialGeometry credits remain in force.
Personal research use only; no external distribution or transmission.
-/
noncomputable section
open Set Metric MeasureTheory
namespace PDELibNextR25.DomainPoissonWellPosed
open PDELibNextR7.MovingProjection
open PDELibNextR22.SmoothWeakEquation
open DomainPoissonData
open DomainContinuousExtension

/-- The explicit original weak Dirichlet problem, with source given only on
its actual closure. This proposition contains no solution representation. -/
def IsSolution (D : Domain) (f : C(closure D.region,ℝ)) (u : ℂ → ℝ) : Prop :=
  ContinuousOn u (closure D.region) ∧
  (∀x∈frontier D.region,u x=0) ∧
  SmoothWeakOn D.region u (fun _=>0) (fun x=>-source D f x)

/-- The actual closure-data construction solves the original weak problem. -/
theorem field_isSolution (D : Domain) (f : C(closure D.region,ℝ)) :
    IsSolution D f (field D f) :=
  ⟨(field D f).continuous.continuousOn,fun _ hx=>field_boundary D f hx,field_smooth_weak D f⟩

/-- Identification follows from the true weak PDE and boundary condition,
without assuming regularity upgrades or any representation of the candidate. -/
theorem identify (D : Domain) (f : C(closure D.region,ℝ)) {u : ℂ → ℝ}
    (hu : IsSolution D f u) : EqOn u (field D f) (closure D.region) := by
  apply GeneralDomainWeakIdentification.same_source D hu.1
    (field D f).continuous.continuousOn hu.2.2 (field_smooth_weak D f)
  intro x hx
  rw [hu.2.1 x hx,field_boundary D f hx]

/-- Every pair of continuous weak candidates with the same original source
and zero trace agrees throughout the original closure. -/
theorem same_source (D : Domain) (f : C(closure D.region,ℝ)) {u v : ℂ → ℝ}
    (hu : IsSolution D f u) (hv : IsSolution D f v) :
    EqOn u v (closure D.region) := by
  intro x hx
  exact (identify D f hu hx).trans (identify D f hv hx).symm

/-- Stability of arbitrary physical candidates, using a bound on source
difference only inside the original domain, not on any chosen extension. -/
theorem stability (D : Domain) {f g : C(closure D.region,ℝ)} {u v : ℂ → ℝ}
    (hu : IsSolution D f u) (hv : IsSolution D g v) {R M : ℝ}
    (hR : 0≤R) (hM : 0≤M) (hgeometry : ∀x∈closure D.region,‖x‖≤R)
    (hload : ∀x∈D.region,|source D f x-source D g x|≤M) :
    ∀x∈closure D.region,|u x-v x|≤M*R^2/4 := by
  have H := PDELibNextR24.GeneralDomainContinuousPoisson.stability D
    (extend_compact D f) (extend D f).continuous
    (extend_compact D g) (extend D g).continuous hR hM hgeometry
    (fun x hx => by
      have hf : extend D f x=source D f x :=
        (extend_apply D f ⟨x,subset_closure hx⟩).trans (source_apply D f ⟨x,subset_closure hx⟩).symm
      have hg : extend D g x=source D g x :=
        (extend_apply D g ⟨x,subset_closure hx⟩).trans (source_apply D g ⟨x,subset_closure hx⟩).symm
      rw [hf,hg]
      exact hload x hx)
  intro x hx
  rw [identify D f hu hx,identify D g hv hx]
  exact H x hx

/-- Actual source norm control for every continuous weak candidate. -/
theorem pointwise_bound (D : Domain) {f : C(closure D.region,ℝ)} {u : ℂ → ℝ}
    (hu : IsSolution D f u) {R : ℝ}
    (hR : 0≤R) (hgeometry : ∀x∈closure D.region,‖x‖≤R) :
    ∀x∈closure D.region,‖u x‖≤‖f‖*R^2/4 := by
  intro x hx
  rw [identify D f hu hx]
  exact ((field D f).norm_coe_le_norm x).trans (field_norm_le D f hR hgeometry)

/-- For every actual continuous closure source, the weak Dirichlet problem
has a solution and is unique on the closure. No source extension is requested. -/
theorem exists_unique_on_closure (D : Domain) (f : C(closure D.region,ℝ)) :
    ∃u : ℂ → ℝ,IsSolution D f u ∧
      ∀v : ℂ → ℝ,IsSolution D f v → EqOn v u (closure D.region) := by
  refine ⟨field D f,field_isSolution D f,?_⟩
  intro v hv
  exact identify D f hv

end PDELibNextR25.DomainPoissonWellPosed
