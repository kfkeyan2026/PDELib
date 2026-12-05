import PDELibNextR25.Bubble.DomainPoissonData
import PDELibNextR25.Bubble.GeneralDomainContinuousAlgebra
import PDELibNextR24.Bubble.HarmonicSpatialDerivative

/-!
# The actual bounded linear zero-Dirichlet Poisson operator

Original private PDELib R25 proofs by OpenAI Codex /root. The chosen compact
Tietze extension is not linear. Source locality and the proved linearity of
the actual mollification/Banach-limit Poisson construction give linearity
of the resulting physical solver. The norm bound is the actual R²/4 barrier
estimate. Its range belongs to the genuine closed kernel of boundary trace,
providing a complete zero-Dirichlet space for subsequent PDE constructions.
This is the ordinary Poisson operator, not the singular projected Jacobi
complement inverse. Preserve inherited source credits and private-use scope.
-/
noncomputable section
open Set Metric
open scoped BoundedContinuousFunction
namespace PDELibNextR25.DomainPoissonOperator
open PDELibNextR7.MovingProjection
open DomainPoissonData DomainContinuousExtension

/-- Physical additivity is independent of arbitrary off-domain extensions. -/
theorem field_add (D : Domain) (f g : C(closure D.region,ℝ)) :
    field D (f+g)=field D f+field D g := by
  have E := field_eq_of_extension D (f+g)
    ((extend_compact D f).add (extend_compact D g))
    ((extend D f).continuous.add (extend D g).continuous)
    (fun x => by
      change extend D f x+extend D g x=f x+g x
      rw [extend_apply,extend_apply])
  exact E.trans (GeneralDomainContinuousAlgebra.solution_add D
    (extend_compact D f) (extend D f).continuous
    (extend_compact D g) (extend D g).continuous)

/-- Physical scalar linearity does not assume a linear Tietze extension. -/
theorem field_smul (D : Domain) (f : C(closure D.region,ℝ)) (c : ℝ) :
    field D (c • f)=c • field D f := by
  have E := field_eq_of_extension D (c • f)
    (GeneralDomainPoissonAlgebra.compact_smul (extend_compact D f) c)
    ((extend D f).continuous.const_smul c)
    (fun x => by
      change c*extend D f x=c*f x
      rw [extend_apply])
  exact E.trans (GeneralDomainContinuousAlgebra.solution_smul D
    (extend_compact D f) (extend D f).continuous c)

/-- Actual continuous zero-extended solution operator, with original input norm. -/
def ambientPoisson (D : Domain) : C(closure D.region,ℝ) →L[ℝ] (ℂ →ᵇ ℝ) := by
  let L : C(closure D.region,ℝ) →ₗ[ℝ] (ℂ →ᵇ ℝ) :=
    { toFun := field D
      map_add' := field_add D
      map_smul' := fun c f => field_smul D f c }
  apply L.mkContinuousOfExistsBound
  obtain ⟨R,hR,hgeometry⟩ := D.compact.isBounded.exists_pos_norm_le
  refine ⟨R^2/4,fun f => ?_⟩
  change ‖field D f‖≤R^2/4*‖f‖
  convert field_norm_le D f hR.le hgeometry using 1; ring

@[simp] theorem ambientPoisson_apply (D : Domain) (f : C(closure D.region,ℝ)) :
    ambientPoisson D f=field D f := rfl

/-- Ordinary norm-one restriction of an ambient bounded continuous field. -/
def restriction (D : Domain) : (ℂ →ᵇ ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun x => u x,u.continuous.comp continuous_subtype_val⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    1 (fun u => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
        (fun x => u.norm_coe_le_norm x))

/-- The genuine original-closure Poisson solver. -/
def poisson (D : Domain) : C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  (restriction D).comp (ambientPoisson D)

@[simp] theorem poisson_apply (D : Domain) (f : C(closure D.region,ℝ)) :
    poisson D f=closedField D f := rfl

theorem norm_ambientPoisson_le (D : Domain) {R : ℝ}
    (hR : 0≤R) (hgeometry : ∀x∈closure D.region,‖x‖≤R) :
    ‖ambientPoisson D‖≤R^2/4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [ambientPoisson_apply]
  convert field_norm_le D f hR hgeometry using 1; ring

theorem norm_poisson_le (D : Domain) {R : ℝ}
    (hR : 0≤R) (hgeometry : ∀x∈closure D.region,‖x‖≤R) :
    ‖poisson D‖≤R^2/4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [poisson_apply]
  convert closedField_norm_le D f hR hgeometry using 1; ring

theorem poisson_boundary (D : Domain) (f : C(closure D.region,ℝ))
    (x : frontier D.region) :
    poisson D f ⟨x,frontier_subset_closure x.property⟩=0 :=
  field_boundary D f x.property

/-- Physical stability in the actual closed-domain function-space norm. -/
theorem poisson_stability (D : Domain) (f g : C(closure D.region,ℝ)) {R : ℝ}
    (hR : 0≤R) (hgeometry : ∀x∈closure D.region,‖x‖≤R) :
    ‖poisson D f-poisson D g‖≤‖f-g‖*R^2/4 := by
  rw [← map_sub,poisson_apply]
  exact closedField_norm_le D (f-g) hR hgeometry

/-- The actual zero-boundary subspace, not an abstract supplied complement. -/
def zeroTrace (D : Domain) : Submodule ℝ C(closure D.region,ℝ) :=
  (PDELibNextR24.HarmonicSpatialDerivative.boundaryTrace D).ker

theorem zeroTrace_closed (D : Domain) : IsClosed (zeroTrace D : Set C(closure D.region,ℝ)) :=
  (PDELibNextR24.HarmonicSpatialDerivative.boundaryTrace D).isClosed_ker

instance zeroTrace_complete (D : Domain) : CompleteSpace (zeroTrace D) :=
  (zeroTrace_closed D).completeSpace_coe

/-- The same actual Poisson operator, with its true zero-boundary codomain. -/
def poissonZeroTrace (D : Domain) : C(closure D.region,ℝ) →L[ℝ] zeroTrace D :=
  (poisson D).codRestrict (zeroTrace D) (by
    intro f
    change PDELibNextR24.HarmonicSpatialDerivative.boundaryTrace D (poisson D f)=0
    ext x
    exact poisson_boundary D f x)

@[simp] theorem poissonZeroTrace_coe (D : Domain) (f : C(closure D.region,ℝ)) :
    (poissonZeroTrace D f : C(closure D.region,ℝ))=poisson D f := rfl

end PDELibNextR25.DomainPoissonOperator
