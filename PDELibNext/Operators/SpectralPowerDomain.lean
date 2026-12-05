module

public import PDELibNext.Operators.SpectralPowers
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-! # The linear spectral-power operator on its physical domain
谱幂在其自然定义域上的线性及单射性。 -/
@[expose] public noncomputable section
open scoped InnerProductSpace
namespace PDELib.Operators.SpectralPowers.PositiveInverse
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (T : PositiveInverse H)

/-- The spectral domain is a real vector subspace of the physical Hilbert space. -/
def domain (s : ℝ) : Submodule ℝ H where
  carrier := {u | T.InDomain s u}
  zero_mem' := by
    have he : T.weighted s 0 = 0 := by funext t; simp [weighted]
    change Memℓp (T.weighted s 0) 2
    rw [he]
    exact zero_memℓp
  add_mem' {x y} hx hy := by
    have he : T.weighted s (x+y) = T.weighted s x + T.weighted s y := by
      funext t
      simp [weighted,smul_add]
    change Memℓp (T.weighted s (x + y)) 2
    rw [he]
    exact Memℓp.add hx hy
  smul_mem' a x hx := by
    have he : T.weighted s (a • x) = a • T.weighted s x := by
      funext t
      simp only [weighted,map_smul,lp.coeFn_smul,Pi.smul_apply]
      exact smul_comm _ _ _
    change Memℓp (T.weighted s (a • x)) 2
    rw [he]
    exact Memℓp.const_smul hx a

/-- The (possibly unbounded) fractional power as a linear map on its domain. -/
def operator (s : ℝ) : T.domain s →ₗ[ℝ] H where
  toFun x := T.power s x.1 x.2
  map_add' x y := by
    let a : lp (fun t => T.block t) 2 := ⟨T.weighted s x, x.2⟩
    let b : lp (fun t => T.block t) 2 := ⟨T.weighted s y, y.2⟩
    refine (congrArg T.coordinates.symm ?_).trans (T.coordinates.symm.map_add a b)
    apply lp.ext
    funext t
    change T.weighted s ((x : H) + y) t = T.weighted s x t + T.weighted s y t
    simp [weighted,smul_add]
  map_smul' a x := by
    let b : lp (fun t => T.block t) 2 := ⟨T.weighted s x, x.2⟩
    refine (congrArg T.coordinates.symm ?_).trans (T.coordinates.symm.map_smul a b)
    apply lp.ext
    funext t
    change T.weighted s (a • (x : H)) t = a • T.weighted s x t
    simp only [weighted,map_smul,lp.coeFn_smul,Pi.smul_apply]
    exact smul_comm _ _ _

theorem operator_injective (s : ℝ) : Function.Injective (T.operator s) := by
  apply (injective_iff_map_eq_zero (T.operator s)).mpr
  intro x hx
  apply Subtype.ext
  apply T.coordinates.injective
  rw [Submodule.coe_zero,map_zero]
  apply lp.ext
  funext t
  have hv : T.coordinates (T.power s x.1 x.2) t = 0 := by
    change T.coordinates (T.operator s x) t = 0
    rw [hx,map_zero]
    rfl
  have hh := (T.coordinates_power s x.1 x.2 t).symm.trans hv
  exact (smul_eq_zero.mp hh).resolve_left (Real.rpow_pos_of_pos t.2 _).ne'

/-- The homogeneous graph norm transferred from H along the spectral-power operator. -/
def domainNorm (s : ℝ) : Seminorm ℝ (T.domain s) := (normSeminorm ℝ H).comp (T.operator s)

theorem domainNorm_eq_zero_iff (s : ℝ) (u : T.domain s) :
    T.domainNorm s u = 0 ↔ u = 0 := by
  change ‖T.operator s u‖ = 0 ↔ u = 0
  rw [norm_eq_zero,(T.operator_injective s).eq_iff' (map_zero _)]

/-- Every nonpositive-order spectral power is defined on all of H. -/
theorem inDomain_of_nonpos {s : ℝ} (hs : s ≤ 0) (u : H) : T.InDomain s u := by
  let C : ℝ := (max 1 ‖T.op‖) ^ (-s/2)
  have hC : 0 < C := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  have hp := ((T.coordinates u).prop).const_smul C
  apply hp.mono'
  intro t
  change ‖weight s t • T.coordinates u t‖ ≤ ‖C • T.coordinates u t‖
  by_cases hzero : T.coordinates u t = 0
  · simp [hzero]
  let y := T.coordinates u t
  have hn : 0 < ‖(y : H)‖ := norm_pos_iff.mpr (fun h => hzero (Subtype.ext h))
  have he : T.op (y : H) = t.1 • (y : H) := Module.End.mem_eigenspace_iff.mp y.2
  have hb := T.op.le_opNorm (y : H)
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos t.2] at hb
  have ht : t.1 ≤ ‖T.op‖ := le_of_mul_le_mul_right hb hn
  simp only [norm_smul,Real.norm_eq_abs,weight,
    abs_of_pos (Real.rpow_pos_of_pos t.2 _),abs_of_pos hC]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow t.2.le (ht.trans (le_max_right _ _)) (by linarith)) (norm_nonneg _)

end PDELib.Operators.SpectralPowers.PositiveInverse
