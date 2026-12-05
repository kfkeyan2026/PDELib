import PDELibNextR17.Bubble.DirichletSpace
import PDELibNextR17.Bubble.FullComplement

/-!
# The actual closed codimension-three complement within the Dirichlet space

Original private PDELib R17 implementation by OpenAI Codex /gram_r17.
The original physical moments are restricted to the actual zero-trace space.
The compact Jacobi section has genuine zero outer trace, and its right-inverse
identity is inherited from computed area integrals. Generic split-surjection
results then provide the closed kernel, continuous product decomposition and
codimension. Coordinate uniqueness does not assert uniqueness for any PDE.
Preserve inherited authorship, sources and personal research-use restrictions.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR17.DirichletComplement
open DirichletSpace

-- Pin the standard inherited normed structures before elaborating CLM types.
-- This avoids the compact-open/subtype topology instance diamond.
local instance (δ T : ℝ) (ξ : ℂ) : NormedAddCommGroup (Ambient δ T ξ) := inferInstance
local instance (δ T : ℝ) (ξ : ℂ) : NormedSpace ℝ (Ambient δ T ξ) := inferInstance
local instance (δ T : ℝ) (ξ : ℂ) : NormedAddCommGroup (Space δ T ξ) := inferInstance
local instance (δ T : ℝ) (ξ : ℂ) : NormedSpace ℝ (Space δ T ξ) := inferInstance

private theorem one_le_outer {T : ℝ} (hT : 2≤T) : 1≤T := by linarith

/-- Restrict the actual three area-moment functionals to the zero-trace space. -/
def moments {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) :
    Space δ T ξ →L[ℝ] (Fin 3 → ℝ) :=
  (FullComplement.moments hδ ξ (one_le_outer hT)).comp (zeroTrace δ T ξ).subtypeL

@[simp] theorem moments_apply {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T)
    (u : Space δ T ξ) : moments hδ ξ hT u=
      FullComplement.moments hδ ξ (one_le_outer hT) (u : Ambient δ T ξ) := rfl

/-- The actual smooth-cutoff Jacobi section takes values in the zero-trace space. -/
def sectionOperator {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) :
    (Fin 3 → ℝ) →L[ℝ] Space δ T ξ :=
  (JacobiSection.sectionOperator hδ ξ T).codRestrict (zeroTrace δ T ξ)
    (fun a x hx => JacobiSection.section_trace hδ hT ξ a x hx)

@[simp] theorem section_coe {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T)
    (a : Fin 3 → ℝ) : (sectionOperator hδ ξ hT a : Ambient δ T ξ)=
      JacobiSection.sectionOperator hδ ξ T a := rfl

/-- The restricted moments still recover every coefficient by the actual Gram identity. -/
theorem moments_section {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) (a : Fin 3 → ℝ) :
    moments hδ ξ hT (sectionOperator hδ ξ hT a)=a :=
  FullComplement.moments_section hδ ξ (one_le_outer hT) a

def kernel {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) : Submodule ℝ (Space δ T ξ) :=
  (moments hδ ξ hT).ker

/-- The actual Dirichlet moment kernel is closed in the Banach Dirichlet space. -/
theorem kernel_closed {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) :
    IsClosed (kernel hδ ξ hT : Set (Space δ T ξ)) :=
  (moments hδ ξ hT).isClosed_ker

instance kernel_completeSpace {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) :
    CompleteSpace (kernel hδ ξ hT) := (kernel_closed hδ ξ hT).completeSpace_coe

/-- Membership is precisely the inherited physical three-moment condition. -/
theorem mem_kernel_iff {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) (u : Space δ T ξ) :
    u∈kernel hδ ξ hT ↔ (u : Ambient δ T ξ)∈FullComplement.kernel hδ ξ (one_le_outer hT) :=
  Iff.rfl

def projection {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) :
    Space δ T ξ →L[ℝ] Space δ T ξ :=
  SplitComplement.projection (E:=↥(zeroTrace δ T ξ)) (F:=Fin 3 → ℝ) (moments hδ ξ hT) (sectionOperator hδ ξ hT)

/-- Restricting the projection does not change the actual ambient function. -/
@[simp] theorem projection_coe {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T)
    (u : Space δ T ξ) : (projection hδ ξ hT u : Ambient δ T ξ)=
      FullComplement.projection hδ ξ (one_le_outer hT) (u : Ambient δ T ξ) := rfl

/-- In particular every projected value has the actual zero Dirichlet trace. -/
theorem projection_trace {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T)
    (u : Space δ T ξ) (x : closedBall ξ (δ*Real.exp T))
    (hx : ‖(x:ℂ)-ξ‖=δ*Real.exp T) :
    (projection hδ ξ hT u : Ambient δ T ξ) x=0 :=
  (projection hδ ξ hT u).property x hx

theorem projection_mem {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) (u : Space δ T ξ) :
    projection hδ ξ hT u∈kernel hδ ξ hT :=
  SplitComplement.moment_projection (E:=↥(zeroTrace δ T ξ)) (F:=Fin 3 → ℝ) (moments hδ ξ hT) (sectionOperator hδ ξ hT) (moments_section hδ ξ hT) u

theorem projection_fixed_iff {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T)
    (u : Space δ T ξ) : projection hδ ξ hT u=u ↔ u∈kernel hδ ξ hT :=
  SplitComplement.projection_eq_self_iff (E:=↥(zeroTrace δ T ξ)) (F:=Fin 3 → ℝ) (moments hδ ξ hT) (sectionOperator hδ ξ hT) (moments_section hδ ξ hT) u

theorem projection_idempotent {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) (u : Space δ T ξ) :
    projection hδ ξ hT (projection hδ ξ hT u)=projection hδ ξ hT u :=
  SplitComplement.projection_idempotent (E:=↥(zeroTrace δ T ξ)) (F:=Fin 3 → ℝ) (moments hδ ξ hT) (sectionOperator hδ ξ hT) (moments_section hδ ξ hT) u

theorem decomposition {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) (u : Space δ T ξ) :
    u=projection hδ ξ hT u+sectionOperator hδ ξ hT (moments hδ ξ hT u) :=
  SplitComplement.decomposition (E:=↥(zeroTrace δ T ξ)) (F:=Fin 3 → ℝ) (moments hδ ξ hT) (sectionOperator hδ ξ hT) u

/-- Uniqueness concerns these moment coordinates, not a differential equation. -/
theorem decomposition_unique {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T)
    {u k : Space δ T ξ} {a : Fin 3 → ℝ} (hk : k∈kernel hδ ξ hT)
    (hu : u=k+sectionOperator hδ ξ hT a) :
    k=projection hδ ξ hT u ∧ a=moments hδ ξ hT u :=
  SplitComplement.decomposition_unique (E:=↥(zeroTrace δ T ξ)) (F:=Fin 3 → ℝ) (moments hδ ξ hT) (sectionOperator hδ ξ hT) (moments_section hδ ξ hT) hk hu

theorem topological_complement {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) :
    (kernel hδ ξ hT).IsTopCompl (sectionOperator hδ ξ hT).range :=
  SplitComplement.topological_complement (E:=↥(zeroTrace δ T ξ)) (F:=Fin 3 → ℝ) (moments hδ ξ hT) (sectionOperator hδ ξ hT) (moments_section hδ ξ hT)

/-- A genuine continuous product decomposition inside the zero-trace Banach space. -/
def splitEquiv {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) :
    Space δ T ξ ≃L[ℝ] (kernel hδ ξ hT) × (Fin 3 → ℝ) :=
  SplitComplement.splitEquiv (E:=↥(zeroTrace δ T ξ)) (F:=Fin 3 → ℝ) (moments hδ ξ hT) (sectionOperator hδ ξ hT) (moments_section hδ ξ hT)

/-- The actual Dirichlet moment kernel has codimension exactly three. -/
theorem quotient_finrank {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) :
    Module.finrank ℝ (Space δ T ξ ⧸ kernel hδ ξ hT)=3 := by
  calc
    _ = Module.finrank ℝ (Fin 3 → ℝ) :=
      SplitComplement.quotient_finrank (E:=↥(zeroTrace δ T ξ)) (F:=Fin 3 → ℝ) (moments hδ ξ hT) (sectionOperator hδ ξ hT)
        (moments_section hδ ξ hT)
    _ = 3 := by simp

theorem section_range_finrank {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) :
    Module.finrank ℝ (sectionOperator hδ ξ hT).range=3 := by
  calc
    _ = Module.finrank ℝ (Fin 3 → ℝ) :=
      SplitComplement.section_range_finrank (E:=↥(zeroTrace δ T ξ)) (F:=Fin 3 → ℝ) (moments hδ ξ hT) (sectionOperator hδ ξ hT)
        (moments_section hδ ξ hT)
    _ = 3 := by simp

/-- The projection retains the same parameter-independent bound as the ambient one. -/
theorem projection_norm {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) :
    ‖projection hδ ξ hT‖≤FullComplement.projectionConstant := by
  apply ContinuousLinearMap.opNorm_le_bound _ FullComplement.projectionConstant_nonneg
  intro u
  change ‖(projection hδ ξ hT u : Ambient δ T ξ)‖≤_
  rw [projection_coe]
  exact ((FullComplement.projection hδ ξ (one_le_outer hT)).le_opNorm (u : Ambient δ T ξ)).trans
    (mul_le_mul_of_nonneg_right (FullComplement.projection_norm hδ ξ (one_le_outer hT)) (norm_nonneg _))

end PDELibNextR17.DirichletComplement
