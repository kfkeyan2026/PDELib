module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Tactic.Linarith

/-! # Finite-dimensional observations of operators bounded below on a subspace

A finite-rank approximation controls all subspaces on which the operator has a given
lower bound. For a compact map into an inner product space, one such approximation
works throughout a specified operator-norm ball. 
在算子范数扰动下统一控制超过固定阈值的正交特征模态数量。
-/

@[expose] public section

namespace PDELib.Operators.FiniteModeBounds

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Discarding output modes loses at most the certified operator-norm error times
the input norm, even when the input subspace is not invariant. -/
theorem observation_lower_bound (A : E →L[𝕜] F) (U : Submodule 𝕜 F) (Q : E →L[𝕜] U)
    (V : Submodule 𝕜 E) {c ε : ℝ} (htail : ‖A - U.subtypeL.comp Q‖ ≤ ε)
    (hlower : ∀ x ∈ V, c * ‖x‖ ≤ ‖A x‖) {x : E} (hx : x ∈ V) :
    (c - ε) * ‖x‖ ≤ ‖Q x‖ := by
  have ht := ((A - U.subtypeL.comp Q).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right htail (norm_nonneg x))
  change ‖A x - (Q x : F)‖ ≤ ε * ‖x‖ at ht
  have htri := norm_sub_norm_le (A x) (Q x : F)
  change ‖A x‖ - ‖Q x‖ ≤ ‖A x - (Q x : F)‖ at htri
  rw [sub_mul]
  linarith [hlower x hx]

/-- Every input subspace above the tail threshold injects into the same observed modes. -/
theorem dimension_le_of_tail (A : E →L[𝕜] F) (U : Submodule 𝕜 F)
    [FiniteDimensional 𝕜 U] (Q : E →L[𝕜] U) (V : Submodule 𝕜 E) {c ε : ℝ}
    (htail : ‖A - U.subtypeL.comp Q‖ ≤ ε) (hgap : ε < c)
    (hlower : ∀ x ∈ V, c * ‖x‖ ≤ ‖A x‖) :
    FiniteDimensional 𝕜 V ∧ Module.finrank 𝕜 V ≤ Module.finrank 𝕜 U := by
  let R := Q.toLinearMap.comp V.subtype
  have hinj : Function.Injective R := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hzero : Q (x : E) = 0 := (LinearMap.mem_ker.mp hx : R x = 0)
    have hb := observation_lower_bound A U Q V htail hlower x.property
    rw [hzero, norm_zero] at hb
    apply Subtype.ext
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hb (sub_pos.mpr hgap))
      (norm_nonneg _))
  exact ⟨FiniteDimensional.of_injective R hinj, R.finrank_le_finrank_of_injective hinj⟩

/-- A compact operator into a real or complex inner product space admits finite-dimensional
output approximations in operator norm. The subspace is the span of a finite net for the
image of the unit ball. -/
theorem exists_finite_observation (K : E →L[𝕜] F) (hK : IsCompactOperator K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Submodule 𝕜 F) (_ : FiniteDimensional 𝕜 U) (Q : E →L[𝕜] U),
      ‖K - U.subtypeL.comp Q‖ ≤ ε := by
  obtain ⟨s, hs, himage⟩ := hK.image_closedBall_subset_compact 1
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp hs.totallyBounded ε hε
  let U := Submodule.span 𝕜 t
  let : FiniteDimensional 𝕜 U := FiniteDimensional.span_of_finite 𝕜 ht
  refine ⟨U, inferInstance, U.orthogonalProjectionOnto.comp K, ?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hε.le
  intro x hx
  have hk : K x ∈ s := himage ⟨x, by simp [Metric.mem_closedBall, hx], rfl⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover hk)
  change ‖K x - U.starProjection (K x)‖ ≤ ε
  rw [← dist_eq_norm, U.dist_starProjection_eq_infDist]
  exact (Metric.infDist_le_dist_of_mem (Submodule.subset_span hy : y ∈ U)).trans hxy.le

/-- One count bounds the dimensions for *all* perturbations in the prescribed norm ball
and *all* subspaces on which the perturbed operator gains at least `c`. -/
theorem uniform_dimension_near_compact (K : E →L[𝕜] F) (hK : IsCompactOperator K)
    {δ c : ℝ} (hgap : δ < c) :
    ∃ N : ℕ, ∀ (A : E →L[𝕜] F), ‖A - K‖ ≤ δ →
      ∀ (V : Submodule 𝕜 E), (∀ x ∈ V, c * ‖x‖ ≤ ‖A x‖) →
        FiniteDimensional 𝕜 V ∧ Module.finrank 𝕜 V ≤ N := by
  obtain ⟨U, hU, Q, ht⟩ := exists_finite_observation K hK
    (half_pos (sub_pos.mpr hgap))
  refine ⟨Module.finrank 𝕜 U, fun A hA V hV => ?_⟩
  apply dimension_le_of_tail A U Q V (ε := δ + (c - δ) / 2) _ (by linarith) hV
  exact (norm_sub_le_norm_sub_add_norm_sub A K (U.subtypeL.comp Q)).trans (add_le_add hA ht)

end PDELib.Operators.FiniteModeBounds
