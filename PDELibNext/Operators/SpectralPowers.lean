module

public import PDELib.Operators.CompactEnergySpectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Real powers associated with a strictly positive compact inverse
An orthogonal Hilbert sum indexed by the positive inverse eigenvalues retains each
whole eigenspace. The spectral construction therefore makes no choice of a basis
inside a multiple eigenspace. 正紧逆算子的谱幂以整个特征子空间为坐标。
-/
@[expose] public noncomputable section
open Module.End Submodule
open scoped InnerProductSpace ENNReal
namespace PDELib.Operators.SpectralPowers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A compact inverse with strictly positive quadratic form. -/
structure PositiveInverse (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  op : H →L[ℝ] H
  compact : IsCompactOperator op
  symmetric : op.IsSymmetric
  positive : ∀ x : H, x ≠ 0 → 0 < inner ℝ (op x) x

abbrev Index := {t : ℝ // 0 < t}

namespace PositiveInverse

variable (T : PositiveInverse H)

/-- The eigenspace for the positive inverse eigenvalue t. -/
abbrev block (t : Index) := eigenspace T.op.toLinearMap t.1

theorem hilbertSum :
    IsHilbertSum ℝ (fun t : Index => T.block t) (fun t => (T.block t).subtypeₗᵢ) := by
  let (t : Index) : FiniteDimensional ℝ (T.block t) :=
    ContinuousLinearMap.finite_dimensional_eigenspace T.compact t.1 t.2.ne'
  let (t : Index) : CompleteSpace (T.block t) := FiniteDimensional.completeSpace ℝ _
  apply IsHilbertSum.mkInternal (fun t : Index => T.block t)
    (T.symmetric.orthogonalFamily_eigenspaces.comp Subtype.coe_injective)
  have hall := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot T.compact T.symmetric
  have hdense : (⨆ t : ℝ, eigenspace T.op.toLinearMap t).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hall, Submodule.bot_orthogonal_eq_top]
  rw [← hdense]
  apply Submodule.topologicalClosure_mono
  refine iSup_le fun t => ?_
  by_cases ht : 0 < t
  · exact le_iSup (fun i : Index => T.block i) ⟨t,ht⟩
  · intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have he := mem_eigenspace_iff.mp hx
    change T.op x = t • x at he
    have hp := T.positive x hx0
    rw [he,real_inner_smul_left] at hp
    exact (ht ((mul_pos_iff_of_pos_right (real_inner_self_pos.mpr hx0)).mp hp)).elim

/-- Isometric spectral coordinates in the square-summable family of entire eigenspaces. -/
def coordinates : H ≃ₗᵢ[ℝ] lp (fun t : Index => T.block t) 2 :=
  T.hilbertSum.linearIsometryEquiv

theorem coordinates_inverse (x : H) (t : Index) :
    T.coordinates (T.op x) t = t.1 • (T.coordinates x t) := by
  classical
  have hp (u : H) (y : T.block t) :
      inner ℝ (T.coordinates u t) y = inner ℝ u (y : H) := by
    rw [← lp.inner_single_right (𝕜 := ℝ)]
    rw [← T.coordinates.symm.inner_map_map, T.coordinates.symm_apply_apply]
    congr 1
    exact T.hilbertSum.linearIsometryEquiv_symm_apply_single (i := t) y
  apply ext_inner_right ℝ
  intro y
  calc
    _ = inner ℝ (T.op x) (y : H) := hp _ _
    _ = inner ℝ x (T.op (y : H)) := T.symmetric _ _
    _ = inner ℝ x (t.1 • (y : H)) := by
      rw [show T.op (y : H) = t.1 • (y : H) from mem_eigenspace_iff.mp y.2]
    _ = _ := by rw [real_inner_smul_right,real_inner_smul_left,hp]

/-- Spectral Sobolev weight for A = T⁻¹. Order s denotes the weight λ^(s/2). -/
def weight (s : ℝ) (t : Index) : ℝ := t.1 ^ (-s / 2)

def weighted (s : ℝ) (u : H) (t : Index) : T.block t :=
  weight s t • T.coordinates u t

/-- The L²-based spectral domain with square-summable weighted blocks. -/
def InDomain (s : ℝ) (u : H) : Prop := Memℓp (T.weighted s u) 2

/-- A^(s/2) on its natural L² domain. -/
def power (s : ℝ) (u : H) (hu : T.InDomain s u) : H :=
  T.coordinates.symm ⟨T.weighted s u,hu⟩

theorem coordinates_power (s : ℝ) (u : H) (hu : T.InDomain s u) (t : Index) :
    T.coordinates (T.power s u hu) t = weight s t • T.coordinates u t := by
  simp [power,weighted]

theorem inDomain_zero (u : H) : T.InDomain 0 u := by
  have he : T.weighted 0 u = (T.coordinates u : ∀ t : Index, T.block t) := by
    funext t
    simp [weighted,weight]
  rw [InDomain,he]
  exact (T.coordinates u).prop

theorem power_zero (u : H) : T.power 0 u (T.inDomain_zero u) = u := by
  apply T.coordinates.injective
  ext t
  simp only [coordinates_power,weight,neg_zero,zero_div,Real.rpow_zero,one_smul]

theorem weighted_power (s r : ℝ) (u : H) (hu : T.InDomain r u) :
    T.weighted s (T.power r u hu) = T.weighted (s+r) u := by
  funext t
  rw [weighted,coordinates_power,smul_smul,weighted,weight,weight,weight,
    ← Real.rpow_add t.2]
  congr 2
  ring

theorem inDomain_power_iff (s r : ℝ) (u : H) (hu : T.InDomain r u) :
    T.InDomain s (T.power r u hu) ↔ T.InDomain (s+r) u := by
  simp only [InDomain,T.weighted_power]

theorem power_add (s r : ℝ) (u : H) (hr : T.InDomain r u)
    (hs : T.InDomain (s+r) u) :
    T.power s (T.power r u hr) ((T.inDomain_power_iff s r u hr).mpr hs) =
      T.power (s+r) u hs := by
  exact congrArg T.coordinates.symm (Subtype.ext (T.weighted_power s r u hr))

theorem weighted_inverse (s : ℝ) (u : H) :
    T.weighted (s + 2) (T.op u) = T.weighted s u := by
  funext t
  rw [weighted,weighted,coordinates_inverse,smul_smul,weight,weight]
  congr 1
  calc
    _ = t.1 ^ (-(s+2)/2) * t.1 ^ (1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add t.2]; congr 1; ring

/-- Poisson gain of two spectral orders, in both directions. -/
theorem inDomain_inverse_iff (s : ℝ) (u : H) :
    T.InDomain (s+2) (T.op u) ↔ T.InDomain s u := by
  simp only [InDomain,T.weighted_inverse]

theorem power_inverse (s : ℝ) (u : H) (hu : T.InDomain s u) :
    T.power (s+2) (T.op u) ((T.inDomain_inverse_iff s u).mpr hu) = T.power s u hu := by
  exact congrArg T.coordinates.symm (Subtype.ext (T.weighted_inverse s u))

/-- Homogeneous spectral norm on the domain. -/
def norm (s : ℝ) (u : H) (hu : T.InDomain s u) : ℝ := ‖T.power s u hu‖

theorem norm_inverse (s : ℝ) (u : H) (hu : T.InDomain s u) :
    T.norm (s+2) (T.op u) ((T.inDomain_inverse_iff s u).mpr hu) = T.norm s u hu := by
  exact congrArg (fun v : H => ‖v‖) (T.power_inverse s u hu)


/-- Square-summability criterion in terms of the individual spectral blocks. -/
theorem inDomain_iff_summable (s : ℝ) (u : H) :
    T.InDomain s u ↔ Summable fun t : Index => (weight s t * ‖T.coordinates u t‖)^2 := by
  rw [InDomain,memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hp (t : Index) : |t.1 ^ (-s/2)| = t.1 ^ (-s/2) := abs_of_pos (Real.rpow_pos_of_pos t.2 _)
  simp [weighted,norm_smul,Real.norm_eq_abs,weight,hp]

/-- The squared domain norm is the weighted Parseval sum. -/
theorem norm_sq (s : ℝ) (u : H) (hu : T.InDomain s u) :
    T.norm s u hu ^ 2 = ∑' t : Index, (weight s t * ‖T.coordinates u t‖)^2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (⟨T.weighted s u,hu⟩ : lp (fun t : Index => T.block t) 2)
  have hp (t : Index) : |t.1 ^ (-s/2)| = t.1 ^ (-s/2) := abs_of_pos (Real.rpow_pos_of_pos t.2 _)
  simpa [norm,power,weighted,norm_smul,Real.norm_eq_abs,weight,hp] using h

theorem coordinates_block (t : Index) (y : T.block t) :
    T.coordinates (y : H) = lp.single 2 t y := by
  classical
  apply T.coordinates.symm.injective
  rw [T.coordinates.symm_apply_apply]
  exact (T.hilbertSum.linearIsometryEquiv_symm_apply_single (i := t) y).symm

theorem power_block (s : ℝ) (t : Index) (y : T.block t) :
    ∃ hu : T.InDomain s (y : H), T.power s (y : H) hu = weight s t • (y : H) := by
  classical
  have he : T.weighted s (y : H) = (lp.single 2 t (weight s t • y) :
      lp (fun t : Index => T.block t) 2) := by
    funext k
    by_cases hk : k = t
    · subst k
      simp only [weighted,T.coordinates_block,lp.single_apply_self]
    · simp only [weighted,T.coordinates_block,lp.single_apply_ne _ _ _ hk,smul_zero]
  have hu : T.InDomain s (y : H) := by rw [InDomain,he]; exact (lp.single 2 t _).prop
  refine ⟨hu,?_⟩
  apply T.coordinates.injective
  apply lp.ext
  funext k
  rw [T.coordinates_power,map_smul,T.coordinates_block]
  by_cases hk : k = t
  · subst k; simp
  · simp [Pi.single_eq_of_ne hk]

/-- At order two the unbounded spectral operator is exactly the inverse of T. -/
theorem inverse_power_two (u : H) (hu : T.InDomain 2 u) :
    T.op (T.power 2 u hu) = u := by
  apply T.coordinates.injective
  apply lp.ext
  funext t
  rw [T.coordinates_inverse,T.coordinates_power,smul_smul,weight,
    show -(2:ℝ)/2 = -1 by norm_num,Real.rpow_neg_one,mul_inv_cancel₀ t.2.ne',one_smul]

theorem inDomain_two_iff_mem_range (u : H) :
    T.InDomain 2 u ↔ u ∈ Set.range T.op := by
  constructor
  · intro h
    exact ⟨_,T.inverse_power_two u h⟩
  · rintro ⟨f,rfl⟩
    simpa using (T.inDomain_inverse_iff 0 f).mpr (T.inDomain_zero f)

end PositiveInverse
end PDELib.Operators.SpectralPowers
