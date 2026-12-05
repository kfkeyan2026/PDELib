import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Explicit continuous splitting from a proved moment section

Original private PDELib R17 implementation by OpenAI Codex /split_r17.
The algebraic input is an actual continuous section of the actual moment map.
Downstream physical applications must prove this identity from their Gram
integrals; no PDE inverse or uniqueness statement is an input or conclusion.
Mathlib complement and continuous linear equivalence results are reused with
their original authorship. Preserve all inherited notices and personal use.
-/
noncomputable section
namespace PDELibNextR17.SplitComplement

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (M : E →L[ℝ] F) (J : F →L[ℝ] E)

/-- Subtract the explicit reconstruction of the moments. -/
def projection : E →L[ℝ] E := ContinuousLinearMap.id ℝ E-J.comp M

@[simp] theorem projection_apply (x : E) : projection M J x=x-J (M x) := rfl

variable (hMJ : ∀ y, M (J y)=y)

include hMJ in
theorem moment_surjective : Function.Surjective M := fun y => ⟨J y,hMJ y⟩

include hMJ in
theorem section_injective : Function.Injective J :=
  Function.LeftInverse.injective hMJ

include hMJ in
@[simp] theorem moment_projection (x : E) : M (projection M J x)=0 := by
  simp only [projection_apply,map_sub,hMJ,sub_self]

include hMJ in
@[simp] theorem projection_section (y : F) : projection M J (J y)=0 := by
  simp only [projection_apply,hMJ,sub_self]

include hMJ in
theorem projection_eq_self_iff (x : E) : projection M J x=x ↔ M x=0 := by
  constructor
  · intro H
    simpa only [H] using moment_projection M J hMJ x
  · intro H
    simp only [projection_apply,H,map_zero,sub_zero]

include hMJ in
@[simp] theorem projection_idempotent (x : E) :
    projection M J (projection M J x)=projection M J x :=
  (projection_eq_self_iff M J hMJ _).mpr (moment_projection M J hMJ x)

include hMJ in
theorem projection_comp : (projection M J).comp (projection M J)=projection M J := by
  ext x
  exact projection_idempotent M J hMJ x

theorem decomposition (x : E) : x=projection M J x+J (M x) := by
  simp only [projection_apply,sub_add_cancel]

include hMJ in
/-- Uniqueness of the kernel-plus-section coordinates, not PDE uniqueness. -/
theorem decomposition_unique {x k : E} {y : F} (hk : M k=0) (hx : x=k+J y) :
    k=projection M J x ∧ y=M x := by
  have H : M x=y := by rw [hx,map_add,hk,hMJ,zero_add]
  refine ⟨?_,H.symm⟩
  rw [projection_apply,H,hx,add_sub_cancel_right]

theorem kernel_closed : IsClosed (M.ker : Set E) := M.isClosed_ker

include hMJ in
theorem topological_complement : M.ker.IsTopCompl J.range :=
  (J.isTopCompl_range_ker_of_leftInverse M hMJ).symm

include hMJ in
theorem complement : IsCompl M.ker J.range :=
  (topological_complement M J hMJ).isCompl

include hMJ in
theorem projection_range : (projection M J).range=M.ker := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact moment_projection M J hMJ y
  · intro hx
    exact ⟨x,(projection_eq_self_iff M J hMJ x).mpr hx⟩

include hMJ in
theorem projection_kernel : (projection M J).ker=J.range := by
  ext x
  constructor
  · intro hx
    refine ⟨M x,?_⟩
    change x-J (M x)=0 at hx
    exact (sub_eq_zero.mp hx).symm
  · rintro ⟨y,rfl⟩
    exact projection_section M J hMJ y

include hMJ in
/-- The section range is closed, even without a completeness hypothesis. -/
theorem section_range_closed : IsClosed (J.range : Set E) := by
  rw [←projection_kernel M J hMJ]
  exact (projection M J).isClosed_ker

/-- The actual continuous projection with codomain restricted to the kernel. -/
def kernelProjection : E →L[ℝ] M.ker :=
  (projection M J).codRestrict M.ker (moment_projection M J hMJ)

@[simp] theorem kernelProjection_coe (x : E) :
    (kernelProjection M J hMJ x : E)=projection M J x := rfl

/-- Coordinates consist of the projected kernel vector and the actual moments. -/
def coordinates : E →L[ℝ] M.ker × F := (kernelProjection M J hMJ).prod M

/-- Reconstruction uses the explicit section, not a choice of a preimage. -/
def reconstruct : M.ker × F →L[ℝ] E := M.ker.subtypeL.coprod J

@[simp] theorem coordinates_apply (x : E) :
    coordinates M J hMJ x=(kernelProjection M J hMJ x,M x) := rfl

@[simp] theorem reconstruct_apply (x : M.ker × F) :
    reconstruct M J x=(x.1 : E)+J x.2 := rfl

theorem reconstruct_coordinates (x : E) :
    reconstruct M J (coordinates M J hMJ x)=x := by
  exact (decomposition M J x).symm

theorem coordinates_reconstruct (x : M.ker × F) :
    coordinates M J hMJ (reconstruct M J x)=x := by
  rcases x with ⟨k,y⟩
  apply Prod.ext
  · apply Subtype.ext
    change projection M J ((k:E)+J y)=(k:E)
    rw [map_add,(projection_eq_self_iff M J hMJ (k:E)).mpr k.property,
      projection_section M J hMJ,add_zero]
  · change M ((k:E)+J y)=y
    rw [map_add,show M (k:E)=0 from k.property,hMJ,zero_add]

/-- A genuine topological direct-sum coordinate equivalence. -/
def splitEquiv : E ≃L[ℝ] M.ker × F :=
  ContinuousLinearEquiv.equivOfInverse (coordinates M J hMJ) (reconstruct M J)
    (reconstruct_coordinates M J hMJ) (coordinates_reconstruct M J hMJ)

@[simp] theorem splitEquiv_apply (x : E) :
    splitEquiv M J hMJ x=(kernelProjection M J hMJ x,M x) := rfl

@[simp] theorem splitEquiv_symm_apply (x : M.ker × F) :
    (splitEquiv M J hMJ).symm x=(x.1 : E)+J x.2 := rfl

/-- Operator control is expressed in the actual moment and section norms. -/
theorem projection_norm_bound : ‖projection M J‖≤1+‖J‖*‖M‖ := by
  exact (norm_sub_le _ _).trans
    (add_le_add ContinuousLinearMap.norm_id_le (ContinuousLinearMap.opNorm_comp_le J M))

theorem projection_apply_norm_bound (x : E) :
    ‖projection M J x‖≤(1+‖J‖*‖M‖)*‖x‖ :=
  ((projection M J).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (projection_norm_bound M J) (norm_nonneg x))

/-- Quotient coordinates are the actual surjective moment map. -/
def quotientEquiv : (E ⧸ M.ker) ≃ₗ[ℝ] F :=
  M.toLinearMap.quotKerEquivOfSurjective (moment_surjective M J hMJ)

include hMJ in
theorem quotient_finrank : Module.finrank ℝ (E ⧸ M.ker)=Module.finrank ℝ F :=
  (quotientEquiv M J hMJ).finrank_eq

include hMJ in
theorem section_range_finrank : Module.finrank ℝ J.range=Module.finrank ℝ F :=
  LinearMap.finrank_range_of_inj (section_injective M J hMJ)

include hMJ in
theorem quotient_finiteDimensional [FiniteDimensional ℝ F] :
    FiniteDimensional ℝ (E ⧸ M.ker) :=
  (quotientEquiv M J hMJ).symm.finiteDimensional

include hMJ in
theorem section_range_finiteDimensional [FiniteDimensional ℝ F] :
    FiniteDimensional ℝ J.range :=
  (LinearEquiv.ofInjective J.toLinearMap (section_injective M J hMJ)).finiteDimensional

end PDELibNextR17.SplitComplement
