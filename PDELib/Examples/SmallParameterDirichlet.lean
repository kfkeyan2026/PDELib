module

public import PDELib.External.OpenAI.Analysis.PDE.Variational.Tests
public import PDELib.Perturbation.PicardExpansion
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A small-parameter semilinear Dirichlet problem on the unit cube in every
positive finite dimension. The energy space is the closure in L² of actual
gradients of smooth functions vanishing outside the open cube. 
在正维单位立方体上证明小参数非线性 Poisson 方程的唯一性及一阶展开。
-/
@[expose] public section
noncomputable section

open Set MeasureTheory
open PDELib.External.OpenAI.Analysis.PDE.Variational
open scoped InnerProductSpace NNReal

namespace PDELib.Examples.SmallParameterDirichlet

/-- Interior of the unit cube in dimension `m + 1`. -/
def cube (m : ℕ) : Set (CellCoordinates m) := {x | ∀ i, 0 < x i ∧ x i < 1}

abbrev Energy (m : ℕ) := PeriodicH10 (0 : CellCoordinates m) 1 (cube m) ∅
abbrev Data (m : ℕ) := Lp ℝ 2 (volume.restrict (Icc (0 : CellCoordinates m) 1))

/-- The L² scalar value associated to an energy-space gradient. -/
def value (m : ℕ) : Energy m →L[ℝ] Data m := periodicValue 0 1 (cube m) ∅

variable {m : ℕ}

theorem norm_value_le (u : Energy m) : ‖value m u‖ ≤ 2 * ‖u‖ := by
  let k : Fin (m + 1) := 0
  have face : ∀ y ∈ Icc ((0 : CellCoordinates m) ∘ k.succAbove)
      ((1 : CellCoordinates m) ∘ k.succAbove), k.insertNth 1 y ∉ cube m := by
    intro y _ hy
    simpa using (hy k).2
  simpa [value] using norm_periodicValue_le (0 : CellCoordinates m) 1 (by intro i; norm_num)
    (cube m) ∅ k face u

/-- The weak inverse Dirichlet Laplacian on L² source data. -/
def poisson (m : ℕ) : Data m →L[ℝ] Energy m := (value m).adjoint

theorem norm_poisson_le (g : Data m) : ‖poisson m g‖ ≤ 2 * ‖g‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [poisson, LinearIsometryEquiv.norm_map]
  exact (value m).opNorm_le_bound (by norm_num) norm_value_le

/-- The variational equation for −Δu = ε(g + β(u)), tested against every
energy-space function. Both integrals are on the closed unit cube with volume. -/
def WeakSolution (ε : ℝ) (g : Data m) (β : ℝ → ℝ) (u : Energy m) : Prop :=
  ∀ v : Energy m,
    (∫ x in Icc (0 : CellCoordinates m) 1, inner ℝ (u.val x) (v.val x)) =
      ε * ∫ x in Icc (0 : CellCoordinates m) 1, (g x + β (value m u x)) * value m v x

private def response (g : Data m) {β : ℝ → ℝ} (hβ : LipschitzWith 1 β) (h0 : β 0 = 0)
    (u : Energy m) : Energy m := poisson m (g + hβ.compLp h0 (value m u))

private theorem source_pairing (g : Data m) {β : ℝ → ℝ} (hβ : LipschitzWith 1 β)
    (h0 : β 0 = 0) (u v : Energy m) :
    inner ℝ (g + hβ.compLp h0 (value m u)) (value m v) =
      ∫ x in Icc (0 : CellCoordinates m) 1, (g x + β (value m u x)) * value m v x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add g (hβ.compLp h0 (value m u)), hβ.coeFn_compLp h0 (value m u)]
    with x hadd hcomp
  rw [hadd]
  simp only [Pi.add_apply, hcomp, Function.comp_apply, Real.inner_apply]

private theorem weak_iff_fixed (ε : ℝ) (g : Data m) {β : ℝ → ℝ}
    (hβ : LipschitzWith 1 β) (h0 : β 0 = 0) (u : Energy m) :
    WeakSolution ε g β u ↔ u = ε • response g hβ h0 u := by
  have pairing (v : Energy m) : inner ℝ (ε • response g hβ h0 u) v =
      ε * ∫ x in Icc (0 : CellCoordinates m) 1, (g x + β (value m u x)) * value m v x := by
    rw [real_inner_smul_left, response, poisson, ContinuousLinearMap.adjoint_inner_left,
      source_pairing]
  change (∀ v : Energy m, inner ℝ u v = _) ↔ _
  constructor
  · intro h
    exact ext_inner_right ℝ (fun v => (h v).trans (pairing v).symm)
  · intro h v
    exact (congrArg (fun z => inner ℝ z v) h).trans (pairing v)

/-- The first coefficient of the branch solves the linear Poisson equation. -/
theorem poisson_weak (g : Data m) : WeakSolution 1 g (fun _ => 0) (poisson m g) := by
  intro v
  change inner ℝ (poisson m g) v = _
  rw [poisson, ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  simp only [add_zero, one_mul, Real.inner_apply]

private theorem response_lipschitz (g : Data m) {β : ℝ → ℝ} (hβ : LipschitzWith 1 β)
    (h0 : β 0 = 0) : LipschitzWith 4 (response g hβ h0) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [dist_eq_norm, response, ← map_sub, add_sub_add_left_eq_sub, NNReal.coe_ofNat]
  have h := hβ.norm_compLp_sub_le h0 (value m u) (value m v)
  simp only [NNReal.coe_one, one_mul, ← map_sub] at h
  linarith [norm_poisson_le (hβ.compLp h0 (value m u) - hβ.compLp h0 (value m v)),
    norm_value_le (u - v)]

/-- For |ε| ≤ 1/8 the weak solution is unique in the entire energy space.
For this parameter sign the first coefficient is independent of β. The energy-norm error is
bounded by 16 ε² ‖g‖. -/
theorem exists_unique_expansion (ε : ℝ) (hε : |ε| ≤ 1/8)
    (g : Data m) {β : ℝ → ℝ} (hβ : LipschitzWith 1 β) (h0 : β 0 = 0) :
    ∃ u : Energy m, WeakSolution ε g β u ∧ (∀ v, WeakSolution ε g β v → v = u) ∧
      ‖u - ε • poisson m g‖ ≤ 16 * ε ^ 2 * ‖g‖ := by
  have hs : ‖ε‖₊ * (4 : ℝ≥0) < 1 := by
    change ((‖ε‖₊ * (4 : ℝ≥0) : ℝ≥0) : ℝ) < 1
    simpa only [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat] using
      (show |ε| * 4 < 1 by linarith)
  obtain ⟨u, hu, huniq, herr⟩ := PDELib.Perturbation.Expansion.nonlinear_picard
    (response g hβ h0) 0 (response_lipschitz g hβ h0) ε hs
  refine ⟨u, (weak_iff_fixed ε g hβ h0 u).2 (by simpa using hu), ?_, ?_⟩
  · intro v hv
    exact huniq v (by simpa using (weak_iff_fixed ε g hβ h0 v).1 hv)
  · have h1 := herr 1
    have b : ‖u - ε • poisson m g‖ ≤ |ε| * 4 * (|ε| * ‖poisson m g‖) / (1 - |ε| * 4) := by
      rw [← dist_eq_norm, dist_comm]
      simpa [response] using h1
    refine b.trans ?_
    have hn : 0 ≤ ε ^ 2 * ‖g‖ := by positivity
    apply (div_le_iff₀ (show 0 < 1 - |ε| * 4 by linarith)).2
    calc
      |ε| * 4 * (|ε| * ‖poisson m g‖) ≤ |ε| * 4 * (|ε| * (2 * ‖g‖)) := by
        gcongr
        exact norm_poisson_le g
      _ = 8 * (ε ^ 2 * ‖g‖) := by rw [← sq_abs ε]; ring
      _ ≤ 16 * ε ^ 2 * ‖g‖ * (1 - |ε| * 4) := by
        nlinarith [mul_nonneg hn (show 0 ≤ 1/8 - |ε| by linarith)]

/-- The benchmark sign convention −Δu + ε(g + sin u) = 0.
The first-order term is −ε times the Dirichlet Poisson solution for g. -/
theorem sine_dirichlet (ε : ℝ) (hε : |ε| ≤ 1/8) (g : Data m) :
    ∃ u : Energy m, WeakSolution (-ε) g Real.sin u ∧
      (∀ v, WeakSolution (-ε) g Real.sin v → v = u) ∧
      ‖u + ε • poisson m g‖ ≤ 16 * ε ^ 2 * ‖g‖ := by
  simpa using exists_unique_expansion (-ε) (by simpa using hε) g Real.lipschitzWith_sin Real.sin_zero

end PDELib.Examples.SmallParameterDirichlet
