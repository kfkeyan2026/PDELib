module

/-
Extracted for PDELib from LE1010/DenseStrongLimit.lean.
The original statement and proof are retained, with namespace adaptation.
See inventory/sources.tsv for sources, credits and licensing.
-/
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace PDELib.Analysis.DenseStrongLimit
open Set Filter
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Uniformly bounded linear operators which are Cauchy on a dense set
are strongly Cauchy on the entire original normed source space.
一致有界线性算子在稠密集上Cauchy，推出整个原范数空间上强Cauchy。 -/
theorem cauchySeq_of_dense {S : Set E} (hS : Dense S)
    (T : ℕ → E →L[𝕜] F) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ n, ‖T n‖ ≤ C)
    (hDense : ∀ x ∈ S, CauchySeq (fun n => T n x))
    (x : E) : CauchySeq (fun n => T n x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hden : 0 < 6 * (C+1) := by positivity
  obtain ⟨y,hy,hxy⟩ := hS.exists_dist_lt x (div_pos hε hden)
  obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp (hDense y hy) (ε/3) (by positivity)
  refine ⟨k,fun m hm n hn => ?_⟩
  have hfirst : dist (T m x) (T m y) ≤ C * dist x y :=
    (T m).dist_le_opNorm x y |>.trans (mul_le_mul_of_nonneg_right (hT m) dist_nonneg)
  have hlast : dist (T n y) (T n x) ≤ C * dist x y := by
    rw [dist_comm (T n y)]
    exact (T n).dist_le_opNorm x y |>.trans
      (mul_le_mul_of_nonneg_right (hT n) dist_nonneg)
  have hsmall : 6 * (C+1) * dist x y < ε := by
    have := (lt_div_iff₀ hden).mp hxy
    nlinarith
  calc
    dist (T m x) (T n x) ≤
        dist (T m x) (T m y) + dist (T m y) (T n y) + dist (T n y) (T n x) :=
      by linarith [dist_triangle (T m x) (T m y) (T n x),
        dist_triangle (T m y) (T n y) (T n x)]
    _ < C * dist x y + ε/3 + C * dist x y := by
      linarith [hk m hm n hn]
    _ < ε := by nlinarith [dist_nonneg (x := x) (y := y)]

variable [CompleteSpace F]

/-- The limit operator is constructed from completeness and the actual
uniform norm bound. Neither a pre-existing limit operator nor a full-domain
convergence assumption is required.
由完备性及真实一致范数界构造极限算子，不预设极限算子或全域收敛。 -/
theorem exists_strong_limit {S : Set E} (hS : Dense S)
    (T : ℕ → E →L[𝕜] F) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ n, ‖T n‖ ≤ C)
    (hDense : ∀ x ∈ S, CauchySeq (fun n => T n x)) :
    ∃ L : E →L[𝕜] F, ‖L‖ ≤ C ∧
      ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (L x)) := by
  classical
  have hall : ∀ x : E, ∃ y : F, Tendsto (fun n => T n x) atTop (𝓝 y) :=
    fun x => cauchySeq_tendsto_of_complete (cauchySeq_of_dense hS T C hC hT hDense x)
  choose f hf using hall
  let B : E →ₗ[𝕜] F :=
    { toFun := f
      map_add' := fun x y => by
        apply tendsto_nhds_unique (hf (x+y))
        simpa only [map_add] using (hf x).add (hf y)
      map_smul' := fun a x => by
        apply tendsto_nhds_unique (hf (a • x))
        simpa only [map_smul,RingHom.id_apply] using (hf x).const_smul a }
  have hbound : ∀ x : E, ‖B x‖ ≤ C * ‖x‖ := by
    intro x
    exact le_of_tendsto (hf x).norm (Eventually.of_forall fun n =>
      (T n).le_of_opNorm_le (hT n) x)
  let L : E →L[𝕜] F := B.mkContinuous C hbound
  refine ⟨L,L.opNorm_le_bound hC hbound,fun x => ?_⟩
  exact hf x

def strongLimit {S : Set E} (hS : Dense S)
    (T : ℕ → E →L[𝕜] F) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ n, ‖T n‖ ≤ C)
    (hDense : ∀ x ∈ S, CauchySeq (fun n => T n x)) : E →L[𝕜] F :=
  (exists_strong_limit hS T C hC hT hDense).choose

theorem strongLimit_norm_le {S : Set E} (hS : Dense S)
    (T : ℕ → E →L[𝕜] F) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ n, ‖T n‖ ≤ C)
    (hDense : ∀ x ∈ S, CauchySeq (fun n => T n x)) :
    ‖strongLimit hS T C hC hT hDense‖ ≤ C :=
  (exists_strong_limit hS T C hC hT hDense).choose_spec.1

theorem strongLimit_tendsto {S : Set E} (hS : Dense S)
    (T : ℕ → E →L[𝕜] F) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ n, ‖T n‖ ≤ C)
    (hDense : ∀ x ∈ S, CauchySeq (fun n => T n x)) (x : E) :
    Tendsto (fun n => T n x) atTop (𝓝 (strongLimit hS T C hC hT hDense x)) :=
  (exists_strong_limit hS T C hC hT hDense).choose_spec.2 x

theorem strongLimit_unique {S : Set E} (hS : Dense S)
    (T : ℕ → E →L[𝕜] F) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ n, ‖T n‖ ≤ C)
    (hDense : ∀ x ∈ S, CauchySeq (fun n => T n x))
    (L : E →L[𝕜] F)
    (hL : ∀ x ∈ S, Tendsto (fun n => T n x) atTop (𝓝 (L x))) :
    strongLimit hS T C hC hT hDense = L := by
  apply DFunLike.ext
  have heq := Continuous.ext_on hS
    (strongLimit hS T C hC hT hDense).continuous L.continuous
    (fun x hx => tendsto_nhds_unique (strongLimit_tendsto hS T C hC hT hDense x) (hL x hx))
  exact congrFun heq

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Continuous testing identities on the same dense source set pass to the
constructed strong limit and then to all sources.
同一稠密源集上的连续测试恒等式传到所构造强极限，并推广任意源。 -/
theorem strongLimit_test_identity {S : Set E} (hS : Dense S)
    (T : ℕ → E →L[𝕜] F) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ n, ‖T n‖ ≤ C)
    (hDense : ∀ x ∈ S, CauchySeq (fun n => T n x))
    (A : F →L[𝕜] G) (B : E →L[𝕜] G)
    (hTest : ∀ x ∈ S, Tendsto (fun n => A (T n x)) atTop (𝓝 (B x))) :
    A.comp (strongLimit hS T C hC hT hDense) = B := by
  apply DFunLike.ext
  have heq := Continuous.ext_on hS
    (A.comp (strongLimit hS T C hC hT hDense)).continuous B.continuous
    (fun x hx => tendsto_nhds_unique
      (A.continuous.tendsto _ |>.comp (strongLimit_tendsto hS T C hC hT hDense x))
      (hTest x hx))
  exact congrFun heq

end PDELib.Analysis.DenseStrongLimit
