module

public import PDELib.FunctionSpaces.Sobolev.DirichletGradient
public import PDELib.FunctionSpaces.Sobolev.NonzeroTest
public import PDELib.FunctionSpaces.Sobolev.SubcriticalCompactness
public import PDELib.Variational.PowerExtremal

/-! # Superlinear, subcritical Dirichlet equations for real exponents

The potential energy has exponent `q`, so the power nonlinearity in the
equation `-Δu = |u|^(q-2) u` has degree `q-1`.

对任意非空有界开集、维数至少三及整个超线性次临界指数区间构造非零弱解。
-/

@[expose] public section

noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped ENNReal
open PDELib.FunctionSpaces.Sobolev
open PDELib.Variational

namespace PDELib.Examples

set_option maxHeartbeats 800000

/-- The concrete H¹₀ assertion, including the energy identity. -/
def HasSubcriticalDirichletSolution {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (q : ℝ) : Prop :=
  ∃ u : H10 hΩ, H10.toL2 hΩ u ≠ 0 ∧ MemLp (H10.toL2 hΩ u) (ENNReal.ofReal q) (volume.restrict Ω) ∧
    (∀ v : H10 hΩ, (∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x) =
      ∫ x in Ω, |H10.toL2 hΩ u x| ^ (q - 2) * H10.toL2 hΩ u x * H10.toL2 hΩ v x) ∧
    0 < (∫ x in Ω, |H10.toL2 hΩ u x| ^ q) ∧
    (∑ i : Fin d, ∫ x in Ω, (H1.partialL2 i u.val x) ^ 2) = ∫ x in Ω, |H10.toL2 hΩ u x| ^ q

/-- A compact injective Lᵠ value map together with an energy realization of
H¹₀ yields the physical Dirichlet equation in any dimension. -/
theorem power_solution_of_compact_value {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {q : ℝ} (hq : 2 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : H10 hΩ ≃L[ℝ] H) (hform : ∀ u v : H10 hΩ, inner ℝ (e u) (e v) =
      ∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x)
    (I : H10 hΩ →L[ℝ] DomainLp (ENNReal.ofReal q) Ω) (hc : IsCompactOperator I)
    (hinj : Function.Injective I)
    (hae : ∀ v : H10 hΩ, I v =ᵐ[volume.restrict Ω] H10.toL2 hΩ v) :
    HasSubcriticalDirichletSolution hΩ q := by
  let j := I.comp e.symm.toContinuousLinearMap
  have hcompact : IsCompactOperator j := hc.comp_clm _
  have hJn : j ≠ 0 := by
    obtain ⟨v, hv⟩ := H10.exists_toL2_ne_zero hΩ hne
    intro he
    have hz : j (e v) = 0 := by rw [he]; rfl
    have hv' : I v = I 0 := by simpa [j] using hz
    exact hv (by rw [hinj hv', map_zero])
  obtain ⟨w, hw, heq⟩ := exists_nonzero_power hq j hcompact hJn
  let u := e.symm w
  have huv : I u ≠ 0 := hw
  have hu2 : H10.toL2 hΩ u ≠ 0 := by
    intro hz
    apply huv
    apply Lp.ext
    have h := hae u
    rw [hz] at h
    exact h.trans ((Lp.coeFn_zero ℝ 2 _).trans (Lp.coeFn_zero ℝ (ENNReal.ofReal q) _).symm)
  have hweak (v : H10 hΩ) :
      (∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x) =
        ∫ x in Ω, |H10.toL2 hΩ u x| ^ (q - 2) * H10.toL2 hΩ u x * H10.toL2 hΩ v x := by
    rw [← hform]
    change inner ℝ (e (e.symm w)) (e v) = _
    rw [e.apply_symm_apply, heq]
    change (∫ x in Ω, |I u x| ^ (q - 2) * I u x * I (e.symm (e v)) x) = _
    rw [e.symm_apply_apply]
    apply integral_congr_ae
    filter_upwards [hae u, hae v] with x hx hy
    rw [hx, hy]
  have he : ‖I u‖ ^ q = ∫ x in Ω, |H10.toL2 hΩ u x| ^ q :=
    (norm_power_eq_integral hq (I u)).trans (integral_congr_ae (by
      filter_upwards [hae u] with x hx
      rw [hx]))
  refine ⟨u, hu2, (Lp.memLp (I u)).ae_eq (hae u), hweak, ?_, ?_⟩
  · rw [← he]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr huv) _
  · have hpow (s : ℝ) : |s| ^ (q - 2) * s * s = |s| ^ q := by
      calc
        _ = |s| ^ (q - 2) * |s| ^ (2 : ℕ) := by rw [sq_abs]; ring
        _ = |s| ^ (q - 2 + (2 : ℕ)) :=
          (Real.rpow_add_natCast' (abs_nonneg _) (n := 2) (by push_cast; linarith)).symm
        _ = _ := by push_cast; ring_nf
    simpa only [← sq, hpow] using hweak u


/-- Transport a compact-embedding extremizer to the concrete weak equation
when the gradient realization of H¹₀ has already been identified. -/
theorem subcritical_solution_of_gradient_equiv {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hd : 2 < (d : ℝ)) {q : ℝ} (hq : 2 < q) (hcritical : q < (d : ℝ) * 2 / (d - 2))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : H10 hΩ ≃L[ℝ] H) (hform : ∀ u v : H10 hΩ, inner ℝ (e u) (e v) =
      ∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x) :
    HasSubcriticalDirichletSolution hΩ q := by
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  have hq' : ENNReal.ofReal q < ENNReal.ofReal ((d : ℝ) * 2 / (d - 2)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hcritical
  exact power_solution_of_compact_value hΩ hne hq e hform
    (H10.subcriticalInclusion hΩ hb hd hq') (H10.isCompactOperator_subcriticalInclusion hΩ hb hd hq')
    (H10.subcriticalInclusion_injective hΩ hb hd hq') (H10.subcriticalInclusion_ae hΩ hb hd hq')

/-- A nonzero weak solution for every superlinear subcritical real power
on any nonempty bounded open set in dimension at least three. In conventional
PDE notation the exponent of the nonlinearity is `p=q-1`, with
`1 < p < (d+2)/(d-2)`. -/
theorem exists_subcritical_power_dirichlet {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (hd : 2 < (d : ℝ)) {q : ℝ} (hq : 2 < q)
    (hcritical : q < (d : ℝ) * 2 / (d - 2)) :
    HasSubcriticalDirichletSolution hΩ q := by
  let : NeZero d := ⟨by intro h; subst d; norm_num at hd⟩
  let : CompleteSpace (DirichletGradient.Energy hΩ) := DirichletGradient.complete hΩ hb hd
  exact subcritical_solution_of_gradient_equiv hΩ hb hne hd hq hcritical
    (DirichletGradient.equiv hΩ hb hd) (DirichletGradient.dirichlet_form hΩ hb hd)

/-- The three-dimensional power range, expressed as `2 < q < 6` for the
potential energy. -/
theorem exists_subcritical_power_dirichlet_three
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) {q : ℝ} (hq : 2 < q) (h6 : q < 6) :
    HasSubcriticalDirichletSolution hΩ q :=
  exists_subcritical_power_dirichlet hΩ hb hne (by norm_num) hq (by norm_num; exact h6)

end PDELib.Examples
