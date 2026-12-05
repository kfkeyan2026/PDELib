module

public import PDELib.FunctionSpaces.Sobolev.PlanarEmbedding

/-! # Compact H¹₀ inclusion in every finite Lᵖ in dimension two
在任意有界平面开集上，所有有限指数的函数值映射都是紧算子。
-/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PDELib.FunctionSpaces.Sobolev.H10
variable {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
variable {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 ≤ q)

theorem planarInclusion_ae (u : H10 hΩ) :
    planarInclusion hΩ hb hq u =ᵐ[volume.restrict Ω] toL2 hΩ u :=
  (memLp_planar hΩ hb hq u).coeFn_toLp

theorem planarInclusion_injective : Function.Injective (planarInclusion hΩ hb hq) := by
  intro u v he
  apply Subtype.ext
  apply H1.ext_ae hΩ
  exact (planarInclusion_ae hΩ hb hq u).symm.trans (he ▸ planarInclusion_ae hΩ hb hq v)

/-- Planar Rellich theorem for all real finite exponents at least one. -/
theorem isCompactOperator_planarInclusion : IsCompactOperator (planarInclusion hΩ hb hq) := by
  let r := ENNReal.ofReal (q+1)
  have hqr : ENNReal.ofReal q < r := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hr : 1 ≤ q+1 := by linarith
  let : Fact (1 ≤ r) := ⟨(Fact.out : 1 ≤ ENNReal.ofReal q).trans hqr.le⟩
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let T := planarInclusion hΩ hb hr
  let K := closure (toL2 hΩ '' Metric.closedBall (0 : H10 hΩ) 1)
  refine ⟨{y | eLpNorm y r (volume.restrict Ω) ≤ 1 ∧ ∃ z ∈ K, y =ᵐ[volume.restrict Ω] z},
    isCompact_subcritical_classes hqr ENNReal.ofReal_ne_top K (isCompact_closure_image_closedBall hΩ hb 1)
      ENNReal.one_ne_top, ?_⟩
  have hnear : ∀ᶠ u in 𝓝 (0 : H10 hΩ), T u ∈ Metric.closedBall 0 1 := by
    have h := T.continuous.tendsto (0 : H10 hΩ)
    rw [map_zero] at h
    exact h (Metric.closedBall_mem_nhds _ zero_lt_one)
  filter_upwards [Metric.closedBall_mem_nhds (0 : H10 hΩ) zero_lt_one, hnear] with u hu hTu
  have hmem := planarInclusion_ae hΩ hb hq u
  refine ⟨?_, toL2 hΩ u, subset_closure ⟨u, hu, rfl⟩, hmem⟩
  rw [eLpNorm_congr_ae (hmem.trans (planarInclusion_ae hΩ hb hr u).symm),
    ← Lp.eNorm_def, ← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by simpa only [Metric.mem_closedBall, dist_zero_right] using hTu)

end PDELib.FunctionSpaces.Sobolev.H10
