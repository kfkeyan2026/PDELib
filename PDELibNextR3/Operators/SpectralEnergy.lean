module

public import PDELibNext.Operators.SpectralPowers
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The square-root domain of a compact form inverse
With P = j j*, the domain of P⁻¹ᐟ² is exactly the range of j. Its spectral norm equals
the norm on the form space. 平方根定义域等同于能量空间的函数值，范数也完全相等。 -/
@[expose] public noncomputable section
open scoped InnerProductSpace
namespace PDELib.Operators.SpectralPowers
namespace PositiveInverse
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (T : PositiveInverse H) (j : V →L[ℝ] H) (hfac : ∀ x, T.op x = j (j.adjoint x))

private theorem weight_one_sq (t : Index) : weight 1 t * weight 1 t * t.1 = 1 := by
  rw [weight,← Real.rpow_add t.2, show -(1:ℝ)/2 + -1/2 = -1 by norm_num,
    Real.rpow_neg_one,inv_mul_cancel₀ t.2.ne']

private theorem coordinates_inner (t : Index) (x : H) (y : T.block t) :
    inner ℝ (T.coordinates x t) y = inner ℝ x (y : H) := by
  classical
  rw [← lp.inner_single_right (𝕜 := ℝ),← T.coordinates.symm.inner_map_map,
    T.coordinates.symm_apply_apply]
  congr 1
  exact T.hilbertSum.linearIsometryEquiv_symm_apply_single (i := t) y

private def liftBlock (t : Index) : T.block t →ₗᵢ[ℝ] V where
  toLinearMap := weight 1 t • (j.adjoint.toLinearMap.comp (T.block t).subtype)
  norm_map' y := by
    change ‖weight 1 t • j.adjoint (y : H)‖ = ‖y‖
    have hg : T.op (y : H) = t.1 • (y : H) := Module.End.mem_eigenspace_iff.mp y.2
    have hi := j.adjoint_inner_left (j.adjoint (y : H)) (y : H)
    rw [← hfac,hg,real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hi
    have hw : 0 < weight 1 t := Real.rpow_pos_of_pos t.2 _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hw]
    change weight 1 t * ‖j.adjoint (y : H)‖ = ‖(y : H)‖
    have he : (weight 1 t * ‖j.adjoint (y : H)‖)^2 = ‖(y : H)‖^2 := by
      rw [mul_pow,hi,pow_two (weight 1 t),←mul_assoc,weight_one_sq,one_mul]
    nlinarith [norm_nonneg (y : H),mul_nonneg hw.le (norm_nonneg (j.adjoint (y : H)))]

private theorem lift_inner (t : Index) (w : V) (y : T.block t) :
    inner ℝ w (T.liftBlock j hfac t y) =
      weight 1 t * inner ℝ (T.coordinates (j w) t) y := by
  change inner ℝ w (weight 1 t • j.adjoint (y : H)) = _
  rw [real_inner_smul_right,j.adjoint_inner_right,T.coordinates_inner]

private theorem energyHilbertSum (hj : Function.Injective j) :
    IsHilbertSum ℝ (fun t => T.block t) (T.liftBlock j hfac) := by
  let (t : Index) : FiniteDimensional ℝ (T.block t) :=
    ContinuousLinearMap.finite_dimensional_eigenspace T.compact t.1 t.2.ne'
  let (t : Index) : CompleteSpace (T.block t) := FiniteDimensional.completeSpace ℝ _
  apply IsHilbertSum.mk
  · intro t k htk x y
    change inner ℝ (weight 1 t • j.adjoint (x : H)) (weight 1 k • j.adjoint (y : H)) = 0
    rw [real_inner_smul_left,real_inner_smul_right,j.adjoint_inner_right,←hfac,
      show T.op (x : H) = t.1 • (x : H) from Module.End.mem_eigenspace_iff.mp x.2,
      real_inner_smul_left]
    have hxy := T.hilbertSum.OrthogonalFamily htk x y
    change inner ℝ (x : H) (y : H) = 0 at hxy
    simp only [hxy,mul_zero]
  · let R : Submodule ℝ V := ⨆ i, LinearMap.range (T.liftBlock j hfac i).toLinearMap
    have ho : Rᗮ = ⊥ := by
      apply bot_unique
      intro w hw
      change w = 0
      apply hj
      rw [map_zero]
      apply T.coordinates.injective
      rw [map_zero]
      apply lp.ext
      funext t
      change T.coordinates (j w) t = 0
      apply ext_inner_right ℝ
      intro y
      rw [inner_zero_left]
      have hm : T.liftBlock j hfac t y ∈ R :=
        (le_iSup (fun i => LinearMap.range (T.liftBlock j hfac i).toLinearMap) t) ⟨y,rfl⟩
      have hh := Submodule.inner_left_of_mem_orthogonal hm hw
      rw [T.lift_inner] at hh
      exact (mul_eq_zero.mp hh).resolve_left (Real.rpow_pos_of_pos t.2 _).ne'
    change ⊤ ≤ R.topologicalClosure
    rw [← Submodule.orthogonal_orthogonal_eq_closure,ho,Submodule.bot_orthogonal_eq_top]

private theorem weighted_value (hj : Function.Injective j) (w : V) :
    T.weighted 1 (j w) = (T.energyHilbertSum j hfac hj).linearIsometryEquiv w := by
  classical
  let e := (T.energyHilbertSum j hfac hj).linearIsometryEquiv
  funext t
  apply ext_inner_right ℝ
  intro y
  calc
    _ = weight 1 t * inner ℝ (T.coordinates (j w) t) y := real_inner_smul_left _ _ _
    _ = inner ℝ w (T.liftBlock j hfac t y) := (T.lift_inner j hfac t w y).symm
    _ = inner ℝ w (e.symm (lp.single 2 t y)) := by
      rw [(T.energyHilbertSum j hfac hj).linearIsometryEquiv_symm_apply_single]
    _ = inner ℝ (e w) (lp.single 2 t y) := by rw [← e.inner_map_map,e.apply_symm_apply]
    _ = _ := lp.inner_single_right _ _ _

include hfac

/-- Every energy function is in the spectral square-root domain and its two norms agree. -/
theorem norm_one_value (hj : Function.Injective j) (w : V) :
    ∃ hw : T.InDomain 1 (j w), T.norm 1 (j w) hw = ‖w‖ := by
  let e := (T.energyHilbertSum j hfac hj).linearIsometryEquiv
  have he := T.weighted_value j hfac hj w
  have hm : T.InDomain 1 (j w) := by rw [InDomain,he]; exact (e w).prop
  refine ⟨hm,?_⟩
  change ‖T.coordinates.symm ⟨T.weighted 1 (j w), hm⟩‖ = _
  rw [T.coordinates.symm.norm_map, show (⟨T.weighted 1 (j w),hm⟩ : lp (fun t => T.block t) 2) = e w from
    Subtype.ext he,e.norm_map]

/-- The square roots recover the bilinear form on every pair of energy vectors. -/
theorem inner_one_value (hj : Function.Injective j) (x y : V)
    (hx : T.InDomain 1 (j x)) (hy : T.InDomain 1 (j y)) :
    inner ℝ (T.power 1 (j x) hx) (T.power 1 (j y) hy) = inner ℝ x y := by
  let e := (T.energyHilbertSum j hfac hj).linearIsometryEquiv
  have he (z : V) (hz : T.InDomain 1 (j z)) :
      (⟨T.weighted 1 (j z),hz⟩ : lp (fun t => T.block t) 2) = e z :=
    Subtype.ext (T.weighted_value j hfac hj z)
  change inner ℝ (T.coordinates.symm ⟨T.weighted 1 (j x),hx⟩)
    (T.coordinates.symm ⟨T.weighted 1 (j y),hy⟩) = _
  rw [T.coordinates.symm.inner_map_map,he x hx,he y hy,e.inner_map_map]

/-- For a compact positive inverse j j*, the spectral square-root domain is the range of j. -/
theorem inDomain_one_iff_mem_value (hj : Function.Injective j) (u : H) :
    T.InDomain 1 u ↔ u ∈ Set.range j := by
  constructor
  · intro hu
    let e := (T.energyHilbertSum j hfac hj).linearIsometryEquiv
    let z : lp (fun t => T.block t) 2 := ⟨T.weighted 1 u,hu⟩
    refine ⟨e.symm z,?_⟩
    have he := T.weighted_value j hfac hj (e.symm z)
    change T.weighted 1 (j (e.symm z)) = (e (e.symm z) : lp (fun t => T.block t) 2) at he
    rw [e.apply_symm_apply] at he
    apply T.coordinates.injective
    apply lp.ext
    funext t
    have hh := congrFun he t
    change weight 1 t • _ = weight 1 t • _ at hh
    exact (smul_right_injective _ (Real.rpow_pos_of_pos t.2 _).ne') hh
  · rintro ⟨w,rfl⟩
    exact (T.norm_one_value j hfac hj w).choose

end PositiveInverse
end PDELib.Operators.SpectralPowers
