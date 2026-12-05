module

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.CutoffTest

/-! # Caccioppoli's inequality for a weak divergence equation

The test is the square of a smooth cutoff times the energy solution. The
coefficient may be merely measurable and need not be symmetric. The estimate
keeps the forcing term and the cutoff derivative localized in L².

以源项、截断梯度与椭圆常数控制散度型弱解的局部梯度能量。
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak

namespace PDELib.Elliptic

variable {m : ℕ} {Ω : Set (CellCoordinates m)}

/-- The energy estimate obtained by testing `-div (A ∇u) = f` with `η² u`.
The boundedness and coercivity assumptions on the coefficients hold almost
everywhere. The solution is a global energy pair solving the equation on Ω. -/
theorem weak_caccioppoli
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A volume) {lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (hM : ∀ᵐ x ∂volume, ‖A x‖ ≤ Λ)
    (hell : ∀ᵐ x ∂volume, ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (CellCoordinates m)))
    (hweak : WeakDivergenceEquation Ω (fieldMultiplierCLM A hA hM p.2) f)
    (η : CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) {M K : ℝ}
    (hηM : ∀ x, |η x| ≤ M) (hηK : ∀ x, ‖cellGradient η x‖ ≤ K)
    (hs : tsupport η ⊆ Ω) :
    (lam / 2) * ‖cutoffL2 η hη.continuous hηM p.2‖ ^ 2 ≤
      ‖cutoffL2 η hη.continuous hηM f‖ * ‖cutoffL2 η hη.continuous hηM p.1‖ +
      (2 * Λ ^ 2 / lam) *
        ‖vectorProductL2 (cellGradient η) (continuous_cellGradient (hη.of_le (by simp))) hηK p.1‖ ^ 2 := by
  let T := cutoffL2 (V := CellVectors m) (μ := volume) η hη.continuous hηM
  let S := cutoffL2 (V := ℝ) (μ := volume) η hη.continuous hηM
  let B := fieldMultiplierCLM (μ := volume) A hA hM
  let P := T p.2
  let U := vectorProductL2 (μ := volume) (cellGradient η)
    (continuous_cellGradient (hη.of_le (by simp))) hηK p.1
  let q := cutoffH1Pair η (hη.of_le (by simp)) hηM hηK
    (cutoffH1Pair η (hη.of_le (by simp)) hηM hηK p)
  have hs' : tsupport η ∩ univ ⊆ Ω := inter_subset_left.trans hs
  have hq : q ∈ H1Zero Ω :=
    H1Zero.cutoff (H1Zero.cutoff hp η hη hηM hηK inter_subset_right) η hη hηM hηK hs'
  have hgrad : q.2 = T (P + (2 : ℝ) • U) :=
    cutoffH1Pair_twice_gradient η _ hηM hηK p
  have hid : inner ℝ (B P) (P + (2 : ℝ) • U) = inner ℝ (S f) (S p.1) := by
    have ht := hweak.h1Zero_test hq
    rw [hgrad] at ht
    change inner ℝ (B p.2) (cutoffL2 η hη.continuous hηM _) =
      inner ℝ f (cutoffL2 η hη.continuous hηM (S p.1)) at ht
    rw [inner_cutoffL2, inner_cutoffL2, cutoffL2_fieldMultiplier] at ht
    exact ht
  have hBn : ‖B‖ ≤ Λ :=
    ContinuousLinearMap.opNorm_le_bound _ hΛ (norm_fieldMultiplier_le A hA hM)
  have he := cutoff_energy_pointwise B hlam hΛ hBn (fieldMultiplier_lower_bound A hA hM hell)
    1 1 P U
  simp only [one_pow, mul_one, one_smul] at he
  rw [hid] at he
  exact he.trans (add_le_add (real_inner_le_norm _ _) le_rfl)

end PDELib.Elliptic
