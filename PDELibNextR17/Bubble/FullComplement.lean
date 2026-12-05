import PDELibNextR17.Bubble.MomentFunctional
import PDELibNextR17.Bubble.JacobiSection
import PDELibNextR17.Bubble.SplitComplement

/-!
# The actual closed three-moment complement and its uniform projection

Original private PDELib R17 implementation by OpenAI Codex /root.
The section identity is proved from actual area integrals of compactly cut-off
Jacobi modes. The resulting kernel has codimension three and a continuous
direct-sum decomposition. This is uniqueness of coordinates, not uniqueness
for the augmented PDE. Original Mathlib and inherited authorship are retained;
this work is for the commissioning researcher's private research use.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR17.FullComplement
open JacobiSection

def moments {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) :
    Space δ T ξ →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi (fun i => MomentFunctional.moment i hδ ξ hT)

@[simp] theorem moments_apply {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T)
    (u : Space δ T ξ) (i : Fin 3) :
    moments hδ ξ hT u i=MomentFunctional.moment i hδ ξ hT u := rfl

theorem moment_basis (i j : Fin 3) {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) :
    MomentFunctional.moment i hδ ξ hT (basis j hδ ξ T)=
      if i=j then JacobiGram.gram i else 0 := by
  rw [(MomentFunctional.moment_eq_integral i hδ ξ hT (basis j hδ ξ T)
    (v:=cutMode j hδ ξ) (fun _ _ => rfl)).1]
  exact cutMode_pairing i j hδ ξ

theorem moments_section {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) (a : Fin 3 → ℝ) :
    moments hδ ξ hT (sectionOperator hδ ξ T a)=a := by
  funext i
  simp [moments,sectionOperator,map_sum,map_smul,moment_basis,
    (JacobiGram.gram_pos i).ne']

def kernel {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) : Submodule ℝ (Space δ T ξ) :=
  (moments hδ ξ hT).ker

theorem kernel_closed {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) :
    IsClosed (kernel hδ ξ hT : Set (Space δ T ξ)) := (moments hδ ξ hT).isClosed_ker

instance kernel_complete {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) :
    CompleteSpace (kernel hδ ξ hT) := (kernel_closed hδ ξ hT).completeSpace_coe

theorem mem_kernel_iff {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) (u : Space δ T ξ) :
    u∈kernel hδ ξ hT ↔ ∀i : Fin 3,MomentFunctional.moment i hδ ξ hT u=0 := by
  change moments hδ ξ hT u=0 ↔ _
  exact funext_iff

def projection {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) :
    Space δ T ξ →L[ℝ] Space δ T ξ :=
  SplitComplement.projection (moments hδ ξ hT) (sectionOperator hδ ξ T)

@[simp] theorem projection_apply {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T)
    (u : Space δ T ξ) :
    projection hδ ξ hT u=u-sectionOperator hδ ξ T (moments hδ ξ hT u) := rfl

theorem projection_mem {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) (u : Space δ T ξ) :
    projection hδ ξ hT u∈kernel hδ ξ hT :=
  SplitComplement.moment_projection _ _ (moments_section hδ ξ hT) u

theorem projection_fixed_iff {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T)
    (u : Space δ T ξ) : projection hδ ξ hT u=u ↔ u∈kernel hδ ξ hT :=
  SplitComplement.projection_eq_self_iff _ _ (moments_section hδ ξ hT) u

theorem projection_idempotent {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T)
    (u : Space δ T ξ) : projection hδ ξ hT (projection hδ ξ hT u)=projection hδ ξ hT u :=
  SplitComplement.projection_idempotent _ _ (moments_section hδ ξ hT) u

theorem decomposition {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) (u : Space δ T ξ) :
    u=projection hδ ξ hT u+sectionOperator hδ ξ T (moments hδ ξ hT u) :=
  SplitComplement.decomposition _ _ u

theorem decomposition_unique {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T)
    {u k : Space δ T ξ} {a : Fin 3 → ℝ} (hk : k∈kernel hδ ξ hT)
    (hu : u=k+sectionOperator hδ ξ T a) :
    k=projection hδ ξ hT u ∧ a=moments hδ ξ hT u :=
  SplitComplement.decomposition_unique _ _ (moments_section hδ ξ hT) hk hu

theorem topological_complement {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) :
    (kernel hδ ξ hT).IsTopCompl (sectionOperator hδ ξ T).range :=
  SplitComplement.topological_complement _ _ (moments_section hδ ξ hT)

def splitEquiv {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) :
    Space δ T ξ ≃L[ℝ] (kernel hδ ξ hT) × (Fin 3 → ℝ) :=
  SplitComplement.splitEquiv _ _ (moments_section hδ ξ hT)

theorem quotient_finrank {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) :
    Module.finrank ℝ (Space δ T ξ ⧸ kernel hδ ξ hT)=3 := by
  calc
    _ = Module.finrank ℝ (Fin 3 → ℝ) := SplitComplement.quotient_finrank
      (moments hδ ξ hT) (sectionOperator hδ ξ T) (moments_section hδ ξ hT)
    _ = 3 := by simp

theorem section_range_finrank {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) :
    Module.finrank ℝ (sectionOperator hδ ξ T).range=3 := by
  rw [SplitComplement.section_range_finrank (moments hδ ξ hT) (sectionOperator hδ ξ T)
    (moments_section hδ ξ hT)]
  simp

theorem moments_norm {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) :
    ‖moments hδ ξ hT‖≤WeightMass.mass :=
  ContinuousLinearMap.norm_pi_le_of_le (fun i => MomentFunctional.moment_norm i hδ ξ hT)
    WeightMass.mass_nonneg

def projectionConstant : ℝ := 1+sectionConstant*WeightMass.mass

theorem projectionConstant_nonneg : 0≤projectionConstant := by
  unfold projectionConstant
  exact add_nonneg (by norm_num) (mul_nonneg sectionConstant_nonneg WeightMass.mass_nonneg)

theorem projection_norm {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) :
    ‖projection hδ ξ hT‖≤projectionConstant := by
  apply (SplitComplement.projection_norm_bound _ _).trans
  exact add_le_add le_rfl (mul_le_mul (section_norm hδ ξ T) (moments_norm hδ ξ hT)
    (norm_nonneg _) sectionConstant_nonneg)

/-- The actual section has zero outer trace, so projection preserves every outer value. -/
theorem projection_trace {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 1≤T) (hT₂ : 2≤T)
    (u : Space δ T ξ) (x : Metric.closedBall ξ (δ*Real.exp T))
    (hx : ‖(x:ℂ)-ξ‖=δ*Real.exp T) : projection hδ ξ hT u x=u x := by
  change u x-sectionOperator hδ ξ T (moments hδ ξ hT u) x=u x
  rw [section_trace hδ hT₂ ξ _ x hx,sub_zero]

end PDELibNextR17.FullComplement
