import PDELibNextR25.Bubble.DomainPoissonOperator
import PDELibNextR25.Bubble.DomainPoissonWellPosed
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# The actual closed-domain Jacobi equation

Original private PDELib R26 proofs by OpenAI Codex /jacobi_rebuild_r26.
The operator is constructed from the actual R25 Poisson solver and ordinary
pointwise multiplication. Its equation is identified with the original weak
Dirichlet PDE through the proved weak-candidate uniqueness theorem. No inverse,
fixed-point representation, smallness, or classical candidate regularity is
assumed. Mathlib's multiplication operator and all inherited PDELib and fixed
DifferentialGeometry sources retain their original authorship and notices.
Personal research use only; no external publication or transmission.
-/
noncomputable section
open Set Metric MeasureTheory
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR26.JacobiOperator
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR25.DomainPoissonData
open PDELibNextR25.DomainContinuousExtension

/-- The actual potential term, with multiplication performed on the original closure. -/
def potential (D : Domain) (V : C(closure D.region,ℝ)) :
    C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  (poisson D).comp (ContinuousLinearMap.mul ℝ C(closure D.region,ℝ) V)

/-- The Jacobi equation after application of the actual zero-Dirichlet Poisson solver. -/
def jacobi (D : Domain) (V : C(closure D.region,ℝ)) :
    C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ) := 1-potential D V

@[simp] theorem potential_apply (D : Domain) (V u : C(closure D.region,ℝ)) :
    potential D V u=poisson D (V*u) := rfl

@[simp] theorem jacobi_apply (D : Domain) (V u : C(closure D.region,ℝ)) :
    jacobi D V u=u-potential D V u := rfl

theorem potential_sub (D : Domain) (V W : C(closure D.region,ℝ)) :
    potential D V-potential D W=potential D (V-W) := by
  ext u
  simp only [sub_apply,potential_apply,sub_mul,map_sub]

theorem norm_potential_le (D : Domain) (V : C(closure D.region,ℝ)) {R : ℝ}
    (hR : 0≤R) (hgeometry : ∀x∈closure D.region,‖x‖≤R) :
    ‖potential D V‖≤(R^2/4)*‖V‖ := by
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (norm_poisson_le D hR hgeometry)
      (ContinuousLinearMap.opNorm_mul_apply_le ℝ C(closure D.region,ℝ) V)
      (norm_nonneg _) (by positivity))

theorem potential_stability (D : Domain) (V W : C(closure D.region,ℝ)) {R : ℝ}
    (hR : 0≤R) (hgeometry : ∀x∈closure D.region,‖x‖≤R) :
    ‖potential D V-potential D W‖≤(R^2/4)*‖V-W‖ := by
  rw [potential_sub]
  exact norm_potential_le D (V-W) hR hgeometry

/-- The original weak equation `-Δu - Vu = f` and zero boundary condition.
The actual continuous extension merely supplies an ambient representative;
tests are compactly supported inside the original physical domain. -/
def IsJacobiSolution (D : Domain) (V f u : C(closure D.region,ℝ)) : Prop :=
  PDELibNextR25.DomainPoissonWellPosed.IsSolution D (f+V*u) (extend D u)

/-- The physical weak equation is insensitive to values outside the original closure. -/
theorem poisson_candidate_congr (D : Domain) (f : C(closure D.region,ℝ))
    {u v : ℂ → ℝ} (hu : PDELibNextR25.DomainPoissonWellPosed.IsSolution D f u)
    (he : EqOn v u (closure D.region)) :
    PDELibNextR25.DomainPoissonWellPosed.IsSolution D f v := by
  refine ⟨hu.1.congr he,?_,?_⟩
  · intro x hx
    rw [he (frontier_subset_closure hx)]
    exact hu.2.1 x hx
  · intro φ hφ hc hs
    have H := hu.2.2 φ hφ hc hs
    simp only [PDELibNextR15.WeakRemovableBasic.adjoint,zero_mul,add_zero] at H ⊢
    rw [← H]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x∈closure D.region
    · rw [he hx]
    · have hz : Laplacian.laplacian φ x=0 := image_eq_zero_of_notMem_tsupport
        (fun ht => hx (subset_closure (hs
          (tsupport_laplacian_subset φ ht))))
      simp [hz]

/-- Identification uses the original weak PDE and its proved candidate uniqueness. -/
theorem isJacobiSolution_iff (D : Domain) (V f u : C(closure D.region,ℝ)) :
    IsJacobiSolution D V f u ↔ jacobi D V u=poisson D f := by
  constructor
  · intro hu
    have H : u=poisson D (f+V*u) := by
      ext x
      exact (extend_apply D u x).symm.trans
        (PDELibNextR25.DomainPoissonWellPosed.identify D (f+V*u) hu x.property)
    rw [map_add] at H
    rw [jacobi_apply,potential_apply]
    exact sub_eq_iff_eq_add.mpr H
  · intro hu
    have H : u=poisson D (f+V*u) := by
      rw [map_add]
      exact sub_eq_iff_eq_add.mp hu
    apply poisson_candidate_congr D (f+V*u)
      (PDELibNextR25.DomainPoissonWellPosed.field_isSolution D (f+V*u))
    intro x hx
    exact (extend_apply D u ⟨x,hx⟩).trans
      (congrArg (fun w : C(closure D.region,ℝ) => w ⟨x,hx⟩) H)

theorem mem_kernel_iff (D : Domain) (V u : C(closure D.region,ℝ)) :
    u∈(jacobi D V).ker ↔ IsJacobiSolution D V 0 u := by
  rw [isJacobiSolution_iff,map_zero]
  rfl

theorem solution_zero_boundary (D : Domain) (V f u : C(closure D.region,ℝ))
    (hu : IsJacobiSolution D V f u) (x : frontier D.region) :
    u ⟨x,frontier_subset_closure x.property⟩=0 := by
  rw [← extend_apply D u ⟨x,frontier_subset_closure x.property⟩]
  exact hu.2.1 x x.property

theorem kernel_le_zeroTrace (D : Domain) (V : C(closure D.region,ℝ)) :
    (jacobi D V).ker≤zeroTrace D := by
  intro u hu
  change PDELibNextR24.HarmonicSpatialDerivative.boundaryTrace D u=0
  ext x
  exact solution_zero_boundary D V 0 u ((mem_kernel_iff D V u).mp hu) x

end PDELibNextR26.JacobiOperator
