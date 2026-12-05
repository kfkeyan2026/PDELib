module

public import PDELibNextR59.Benchmark.CubicDilation
public import PDELib.Elliptic.SemilinearBarriers
public import PDELib.FunctionSpaces.Sobolev.CriticalInclusion
public import Mathlib.Basic.Real.ConjExponents

/-!
# Extending a three-dimensional cubic distributional identity to energy tests

Original PDELib research code, using the project's critical Sobolev embedding,
smooth approximation in the zero-trace space and the weak gradient pairing.
-/
@[expose] public noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace
open PDELib.FunctionSpaces.Sobolev PDELib.Elliptic
open PDELibNextR59.CubicDilation
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace PDELibNextR59.CubicEnergyTests

variable {Ω : Set Space}

theorem cube_memLp (h : IsOpen Ω) (u : H10 h) :
    MemLp (fun x => (H10.toL2 h u x)^3) 2 (volume.restrict Ω) := by
  let : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hd : 2 < ((3 : ℕ) : ℝ) := by norm_num
  have hq : (6 : ℝ≥0∞) = ENNReal.ofReal (((3 : ℕ) : ℝ) * 2 / (3 - 2)) := by norm_num
  have hu := (Lp.memLp (H10.criticalInclusion h hd hq u)).ae_eq
    (H10.criticalInclusion_ae h hd hq u)
  let : ENNReal.HolderTriple 6 6 3 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  let : ENNReal.HolderTriple 3 6 2 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have h₂ : MemLp (fun x => H10.toL2 h u x * H10.toL2 h u x) 3 (volume.restrict Ω) :=
    hu.fun_mul hu
  simpa only [pow_succ, pow_zero, one_mul] using h₂.fun_mul (r := 2) hu

/-- The critical embedding gives the cubic an L² representative. Density then promotes
the distribution identity to all zero-trace energy tests on an arbitrary open set. -/
theorem all_tests (h : IsOpen Ω) (u : H10 h)
    (hw : Weak Ω (H10.toL2 h u) (fun i => H1.partialL2 i u.val)) :
    ∀ v : H10 h, (∑ i : Fin 3, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x) =
      ∫ x in Ω, (H10.toL2 h u x)^3 * H10.toL2 h v x := by
  let f := (cube_memLp h u).toLp _
  have hf := (cube_memLp h u).coeFn_toLp
  have hs (φ : H1Test Ω) :
      inner ℝ (DirichletGradient.gradient h u) (DirichletGradient.gradient h (WeakComparison.test h φ)) =
      inner ℝ f (H10.toL2 h (WeakComparison.test h φ)) := by
    rw [PiLp.inner_apply, L2.inner_def]
    calc
      _ = ∑ i : Fin 3, ∫ x in Ω, H1.partialL2 i u.val x * coordinateDerivative φ.toFun i x := by
        apply Finset.sum_congr rfl
        intro i _
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [φ.toH1_partialL2_ae h i] with x hx
        change H1.partialL2 i (φ.toH1 h) x * H1.partialL2 i u.val x = _
        rw [hx, mul_comm]
        rfl
      _ = _ := hw.2 φ
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [φ.toH1_toL2_ae h,hf] with x hx hy
        change _ = H1.toL2 (φ.toH1 h) x * f x
        rw [hx, show f x = _ from hy, mul_comm]
  have sol : SemilinearBarriers.Solves h u f := by
    intro v
    obtain ⟨φ,hφ⟩ := H10.exists_smooth_approx h v
    have conv : Tendsto (fun n => WeakComparison.test h (φ n)) atTop (𝓝 v) :=
      tendsto_subtype_rng.mpr hφ
    have eqset : IsClosed {w : H10 h |
        inner ℝ (DirichletGradient.gradient h u) (DirichletGradient.gradient h w) =
        inner ℝ f (H10.toL2 h w)} :=
      isClosed_eq (continuous_const.inner (DirichletGradient.gradient h).continuous)
        (continuous_const.inner (H10.toL2 h).continuous)
    exact eqset.mem_of_tendsto conv (Eventually.of_forall fun n => hs (φ n))
  intro v
  exact ((SemilinearBarriers.solves_iff_integrals h u f).mp sol v).trans
    (integral_congr_ae (hf.mul EventuallyEq.rfl))

end PDELibNextR59.CubicEnergyTests
