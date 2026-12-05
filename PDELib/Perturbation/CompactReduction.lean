module

public import PDELib.Perturbation.HilbertReduction
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Compact perturbations of the identity in Hilbert reduction 
给出单位算子减紧自伴扰动的有限维核和闭值域。
-/
@[expose] public noncomputable section
open ContinuousLinearMap Module
open scoped Topology
namespace PDELib.Perturbation.HilbertReduction
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a compact self-adjoint perturbation of the identity, both the
closed-range and finite-kernel conditions in Lyapunov–Schmidt reduction follow
from compactness. The proof applies the Fredholm alternative to the
orthogonal compression of the compact operator. -/
theorem compact_perturbation (K : H →L[ℝ] H) (hK : IsCompactOperator K) (hself : K.adjoint = K) :
    IsClosed (((1-K).range : Submodule ℝ H) : Set H) ∧
      FiniteDimensional ℝ (1-K).ker := by
  let T : H →L[ℝ] H := 1-K
  let C := T.kerᗮ
  have ht : T.adjoint = T := by simp [T,hself,ContinuousLinearMap.adjoint_one]
  have hm (x : H) : T x ∈ C := by
    change T x ∈ T.kerᗮ
    rw [T.orthogonal_ker, ht]
    exact T.range.le_topologicalClosure (LinearMap.mem_range_self T.toLinearMap x)
  have hinv (x : C) : K x ∈ C := by
    have ha := C.sub_mem x.property (hm x)
    simpa [T] using ha
  let B : C →L[ℝ] C := K.restrict (fun x hx => hinv ⟨x,hx⟩)
  have hb : IsCompactOperator B := hK.restrict' (fun x hx => hinv ⟨x,hx⟩)
  have hne : ¬ Module.End.HasEigenvalue B.toLinearMap 1 := by
    intro he
    obtain ⟨x, hx, hx0⟩ := he.exists_hasEigenvector
    have hv : K x = (x : H) := by
      have h := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)
      simpa [B] using h
    have hk : (x : H) ∈ T.ker := by change (x:H) - K x = 0; rw [hv,sub_self]
    exact hx0 (Subtype.ext (Submodule.disjoint_def.mp T.ker.orthogonal_disjoint _ hk x.property))
  have hr := (hb.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left hne
  rw [spectrum.mem_resolventSet_iff] at hr
  have hbij : Function.Bijective (1-B : C →L[ℝ] C) :=
    ContinuousLinearMap.isUnit_iff_bijective.mp (by simpa using hr)
  have heq : T.range = C := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact hm x
    · intro y hy
      obtain ⟨x,hx⟩ := hbij.surjective (⟨y,hy⟩ : C)
      exact ⟨x,congrArg Subtype.val hx⟩
  have hker : T.ker = Module.End.eigenspace K.toLinearMap 1 := by
    ext x
    change x-K x = 0 ↔ _
    rw [Module.End.mem_eigenspace_iff,one_smul,sub_eq_zero,eq_comm]
    rfl
  constructor
  · change IsClosed (T.range : Set H)
    rw [heq]
    exact T.ker.isClosed_orthogonal
  · change FiniteDimensional ℝ T.ker
    rw [hker]
    exact ContinuousLinearMap.finite_dimensional_eigenspace hK 1 one_ne_zero

end PDELib.Perturbation.HilbertReduction
