module

public import PDELib.FunctionSpaces.Sobolev.DirichletHilbert
public import PDELib.FunctionSpaces.Sobolev.NonzeroTest
public import PDELib.FunctionSpaces.Sobolev.SubcriticalCompactness
public import PDELib.Variational.QuarticExtremal

/-! # A nonzero cubic Dirichlet solution in three dimensions

On any nonempty bounded open set of ℝ³, compactness of the strict subcritical
embedding H¹₀ → L⁴ yields a solution of `-Δu = u³`. The solution lies in the
closure of compact smooth tests. The identity holds for every H¹₀ test, and
its Dirichlet energy equals its strictly positive quartic integral.

对一般三维有界开集构造三次非线性方程的非零能量弱解。
-/

@[expose] public section

noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped ENNReal
open PDELib.FunctionSpaces.Sobolev
open PDELib.Variational

namespace PDELib.Examples

set_option maxHeartbeats 800000

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- A variational weak solution with genuine zero trace, nonzero L² value and
positive energy. All coefficients, boundary data, and the exponent are fixed:
the principal operator is the ordinary Laplacian, the boundary trace is zero,
and the source is the cube of the solution. -/
theorem exists_subcritical_cubic_dirichlet
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ u : H10 hΩ, H10.toL2 hΩ u ≠ 0 ∧ MemLp (H10.toL2 hΩ u) 4 (volume.restrict Ω) ∧
      (∀ v : H10 hΩ, (∑ i : Fin 3, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x) =
        ∫ x in Ω, (H10.toL2 hΩ u x) ^ 3 * H10.toL2 hΩ v x) ∧
      0 < (∫ x in Ω, (H10.toL2 hΩ u x) ^ 4) ∧
      (∑ i : Fin 3, ∫ x in Ω, (H1.partialL2 i u.val x) ^ 2) =
        ∫ x in Ω, (H10.toL2 hΩ u x) ^ 4 := by
  let e := DirichletHilbert.equiv hΩ hb
  let : CompleteSpace (DirichletHilbert.Energy hΩ) := DirichletHilbert.complete hΩ hb
  have hd : 2 < ((3 : ℕ) : ℝ) := by norm_num
  have hq : (4 : ℝ≥0∞) < ENNReal.ofReal (((3 : ℕ) : ℝ) * 2 / (3 - 2)) := by norm_num
  let I := H10.subcriticalInclusion hΩ hb hd hq
  let j := I.comp e.symm.toContinuousLinearMap
  have hcompact : IsCompactOperator j := (H10.isCompactOperator_subcriticalInclusion hΩ hb hd hq).comp_clm _
  have hinj : Function.Injective I := H10.subcriticalInclusion_injective hΩ hb hd hq
  have hJn : j ≠ 0 := by
    obtain ⟨v, hv⟩ := H10.exists_toL2_ne_zero hΩ hne
    intro he
    have hz : j (e v) = 0 := by rw [he]; rfl
    have hv' : I v = I 0 := by simpa [j] using hz
    exact hv (by rw [hinj hv', map_zero])
  obtain ⟨w, hw, heq⟩ := exists_nonzero_quartic j hcompact hJn
  let u := e.symm w
  have huv : I u ≠ 0 := hw
  have hae (v : H10 hΩ) : I v =ᵐ[volume.restrict Ω] H10.toL2 hΩ v :=
    H10.subcriticalInclusion_ae hΩ hb hd hq v
  have hu2 : H10.toL2 hΩ u ≠ 0 := by
    intro hz
    apply huv
    apply Lp.ext
    have h := hae u
    rw [hz] at h
    exact h.trans ((Lp.coeFn_zero ℝ 2 _).trans (Lp.coeFn_zero ℝ 4 _).symm)
  have hu4 : MemLp (H10.toL2 hΩ u) 4 (volume.restrict Ω) := (Lp.memLp (I u)).ae_eq (hae u)
  have hweak (v : H10 hΩ) :
      (∑ i : Fin 3, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x) =
        ∫ x in Ω, (H10.toL2 hΩ u x) ^ 3 * H10.toL2 hΩ v x := by
    rw [← DirichletHilbert.dirichlet_form hΩ hb]
    change inner ℝ (e (e.symm w)) (e v) = _
    rw [e.apply_symm_apply, heq]
    change (∫ x in Ω, (I u x) ^ 3 * (I (e.symm (e v)) x)) = _
    rw [e.symm_apply_apply]
    exact integral_congr_ae (((hae u).pow_const (3 : ℕ)).mul (hae v))
  have he : ‖I u‖ ^ 4 = ∫ x in Ω, (H10.toL2 hΩ u x) ^ 4 :=
    (norm_four_eq_integral (I u)).trans (integral_congr_ae ((hae u).pow_const (4 : ℕ)))
  refine ⟨u, hu2, hu4, hweak, by rw [← he]; exact pow_pos (norm_pos_iff.mpr huv) 4, ?_⟩
  simpa only [← sq, ← pow_succ] using hweak u

/-- The H¹₀ test identity implies the usual distributional identity with the
classical derivatives of each compactly supported smooth test. -/
theorem cubic_identity_on_smooth_tests
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω) (u : H10 hΩ)
    (hweak : ∀ v : H10 hΩ,
      (∑ i : Fin 3, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x) =
      ∫ x in Ω, (H10.toL2 hΩ u x) ^ 3 * H10.toL2 hΩ v x)
    (φ : H1Test Ω) :
    (∑ i : Fin 3, ∫ x in Ω,
      H1.partialL2 i u.val x * fderiv ℝ φ.toFun x (EuclideanSpace.single i 1)) =
      ∫ x in Ω, (H10.toL2 hΩ u x) ^ 3 * φ.toFun x := by
  let v : H10 hΩ := ⟨φ.toH1 hΩ, subset_closure (show φ.toH1 hΩ ∈ smoothH1Submodule hΩ from ⟨φ, rfl⟩)⟩
  calc
    _ = ∑ i : Fin 3, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x := by
      apply Finset.sum_congr rfl
      intro i _
      apply integral_congr_ae
      filter_upwards [H1Test.toH1_partialL2_ae hΩ φ i] with x hx
      change _ = _ * H1.partialL2 i (φ.toH1 hΩ) x
      rw [hx]
    _ = _ := (hweak v).trans (integral_congr_ae (by
      filter_upwards [H1Test.toH1_toL2_ae hΩ φ] with x hx
      change _ * H1.toL2 (φ.toH1 hΩ) x = _
      rw [hx]))

end PDELib.Examples
