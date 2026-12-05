module

public import PDELib.Operators.Neumann
public import PDELib.Operators.Fredholm
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Finite-dimensional resonances for a compact perturbation of a small operator.
The compact factor is constructed from the bounded Neumann inverse. -/
@[expose] public section
noncomputable section
namespace PDELib.Operators.CompactPerturbation
open PDELib.Operators.Neumann
open Module.End
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def compactFactor (S K : H →L[ℝ] H) (hS : ‖S‖ < 1) : H →L[ℝ] H :=
  (oneSubInverse S hS).comp K

theorem fixed_iff (S K : H →L[ℝ] H) (hS : ‖S‖ < 1) (x : H) :
    (S+K) x = x ↔ compactFactor S K hS x = x := by
  constructor
  · intro hx
    change oneSubInverse S hS (K x) = x
    apply Eq.symm
    apply oneSubInverse_unique
    change S x + K x = x at hx
    exact sub_eq_iff_eq_add.mpr (hx.symm.trans (add_comm (S x) (K x)))
  · intro hx
    have h := oneSubInverse_equation S hS (K x)
    change oneSubInverse S hS (K x) = x at hx
    rw [hx] at h
    change S x + K x = x
    abel_nf at *
    grind

/-- No symmetry of S or K is required. Eigenvalue 1 may be present. -/
theorem finite_resonance (S K : H →L[ℝ] H) (hS : ‖S‖ < 1) (hK : IsCompactOperator K) :
    FiniteDimensional ℝ (eigenspace (S+K).toLinearMap 1) := by
  have he : eigenspace (S+K).toLinearMap 1 = eigenspace (compactFactor S K hS).toLinearMap 1 := by
    ext x
    simp only [mem_eigenspace_iff, ContinuousLinearMap.coe_coe, one_smul]
    exact fixed_iff S K hS x
  rw [he]
  exact ContinuousLinearMap.finite_dimensional_eigenspace (hK.clm_comp (oneSubInverse S hS))
    (1 : ℝ) one_ne_zero

/-- Away from resonance the original equation is solvable for every load. -/
theorem unique_solution (S K : H →L[ℝ] H) (hS : ‖S‖ < 1) (hK : IsCompactOperator K)
    (hker : ∀ x, (S+K) x = x → x = 0) (f : H) :
    ∃! u : H, u - (S+K) u = f := by
  let P := compactFactor S K hS
  have hb := Fredholm.compact_fixed_point_inverse P (hK.clm_comp (oneSubInverse S hS))
    (fun x hx => hker x ((fixed_iff S K hS x).mpr hx))
  have he (x : H) : x - (S+K) x = f ↔ x - P x = oneSubInverse S hS f := by
    change x - (S x + K x) = f ↔ x - (oneSubInverse S hS) (K x) = (oneSubInverse S hS) f
    have hs : x - (oneSubInverse S hS) (K x) = (oneSubInverse S hS) f ↔
        x = (oneSubInverse S hS) (f + K x) := by rw [map_add, sub_eq_iff_eq_add]
    rw [hs]
    constructor
    · intro h
      apply oneSubInverse_unique
      abel_nf at *
      grind
    · intro h
      have hg := oneSubInverse_equation S hS (f + K x)
      rw [← h] at hg
      abel_nf at *
      grind
  obtain ⟨u,hu⟩ := hb.surjective (oneSubInverse S hS f)
  exact ⟨u, (he u).mpr hu, fun v hv => hb.injective (((he v).mp hv).trans hu.symm)⟩
end PDELib.Operators.CompactPerturbation
