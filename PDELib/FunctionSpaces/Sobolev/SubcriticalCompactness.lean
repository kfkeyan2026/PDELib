module

public import PDELib.FunctionSpaces.Sobolev.CriticalInclusion
public import PDELib.FunctionSpaces.Sobolev.CompactOperator
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! # Compactness below the critical Sobolev exponent

A common bound in `Lʳ` yields uniform `Lᵠ` integrability when `q<r<∞`.
Rellich convergence in `L²` supplies convergence in measure, and Vitali then
gives convergence in `Lᵠ` on every bounded open domain. 
在有界开集上将 Rellich 紧性与临界估计结合，得到全部次临界实指数的紧嵌入。
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PDELib.FunctionSpaces.Sobolev

section Upgrade
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {q r : ℝ≥0∞}

/-- An `Lʳ`-bounded family has uniformly small `Lᵠ` norm on sets of small
measure whenever `1 ≤ q < r < ∞`. -/
theorem unifIntegrable_of_bounded_higher_exponent {I : Type*} {f : I → X → ℝ}
    (hq : 1 ≤ q) (hqr : q < r) (hr : r ≠ ⊤) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hb : ∀ i, eLpNorm (f i) r μ ≤ C) :
    UnifIntegrable f q μ := by
  have hq' : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' (hqr.trans_le le_top).ne
  have hr' : q.toReal < r.toReal := (ENNReal.toReal_lt_toReal (hqr.trans_le le_top).ne hr).mpr hqr
  have he : 0 < 1 / q.toReal - 1 / r.toReal := sub_pos.mpr (one_div_lt_one_div_of_lt hq' hr')
  apply unifIntegrable_iff'.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := ENNReal.nhds_zero_basis_Iic.eventually_iff.mp
    ((ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC he).eventually
      (Iio_mem_nhds hε))
  refine ⟨δ, hδ, fun i s _ hs => ?_⟩
  calc
    eLpNorm (f i) q (μ.restrict s) ≤
        eLpNorm (f i) r (μ.restrict s) * (μ.restrict s) univ ^ (1 / q.toReal - 1 / r.toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqr.le (hf i).restrict
    _ ≤ C * μ s ^ (1 / q.toReal - 1 / r.toReal) := by
      rw [Measure.restrict_apply_univ]
      gcongr
      exact (eLpNorm_restrict_le _ _ _ _).trans (hb i)
    _ ≤ ε := (hd hs).le

variable [IsFiniteMeasure μ]

/-- Compactness in one finite exponent and uniform boundedness in a higher
exponent imply relative compactness of the same representatives at `q < r`. -/
theorem isCompact_subcritical_classes {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqr : q < r) (hr : r ≠ ⊤) (K : Set (Lp ℝ p μ)) (hK : IsCompact K)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    IsCompact {y : Lp ℝ q μ | eLpNorm y r μ ≤ C ∧ ∃ z ∈ K, y =ᵐ[μ] z} := by
  apply isCompact_iff_isSeqCompact.mpr
  intro seq hs
  choose z hz hrep using fun n => (hs n).2
  obtain ⟨v, hv, k, hk, hlim⟩ := hK.tendsto_subseq hz
  have hm := tendstoInMeasure_of_tendsto_Lp hlim
  have hseq : TendstoInMeasure μ (fun n => (seq (k n) : X → ℝ)) atTop v :=
    hm.congr_left (fun n => (hrep (k n)).symm)
  have hb (n : ℕ) : eLpNorm (seq (k n)) r μ ≤ C := (hs (k n)).1
  have hmeas (n : ℕ) := Lp.aestronglyMeasurable (seq (k n))
  have hvb := eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hb) hseq hmeas
  have hvq : MemLp v q μ := (show MemLp v r μ from hvb.trans_lt (lt_top_iff_ne_top.mpr hC)).mono_exponent hqr.le
  have hui := unifIntegrable_of_bounded_higher_exponent (Fact.out : 1 ≤ q) hqr hr hC hmeas hb
  have hstrong := tendsto_Lp_finite_of_tendstoInMeasure (Fact.out : 1 ≤ q) (hqr.trans_le le_top).ne
    hmeas hvq hui hseq
  refine ⟨hvq.toLp v, ⟨?_, v, hv, hvq.coeFn_toLp⟩, k, hk, ?_⟩
  · exact (eLpNorm_congr_ae hvq.coeFn_toLp).le.trans hvb
  · exact Lp.tendsto_Lp_of_tendsto_eLpNorm v hvq hstrong

end Upgrade

namespace H10
variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The bounded linear inclusion into any finite exponent below the Sobolev critical exponent. -/
def subcriticalInclusion (hd : 2 < (d : ℝ))
    (hq : q < ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2))) :
    H10 hΩ →L[ℝ] DomainLp q Ω :=
  changeExponent (V := H10 hΩ) (μ := volume.restrict Ω) (p := 2) (q := q) (toL2 hΩ) (fun u => by
    let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    have hf : MemW01p (ENNReal.ofReal 2) (toL2 hΩ u) Ω := by simpa using u.memH01 hΩ
    exact (hf.memLp_critical hΩ (by norm_num) hd).mono_exponent hq.le)

theorem subcriticalInclusion_ae (hd : 2 < (d : ℝ))
    (hq : q < ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2))) (u : H10 hΩ) :
    subcriticalInclusion hΩ hb hd hq u =ᵐ[volume.restrict Ω] toL2 hΩ u :=
  (show MemLp (toL2 hΩ u) q (volume.restrict Ω) by
    let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    have hf : MemW01p (ENNReal.ofReal 2) (toL2 hΩ u) Ω := by simpa using u.memH01 hΩ
    exact (hf.memLp_critical hΩ (by norm_num) hd).mono_exponent hq.le).coeFn_toLp

theorem subcriticalInclusion_injective (hd : 2 < (d : ℝ))
    (hq : q < ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2))) :
    Function.Injective (subcriticalInclusion hΩ hb hd hq) := by
  intro u v he
  apply Subtype.ext
  apply H1.ext_ae hΩ
  exact (subcriticalInclusion_ae hΩ hb hd hq u).symm.trans (he ▸ subcriticalInclusion_ae hΩ hb hd hq v)

/-- Rellich–Kondrachov compact inclusion on bounded open sets in dimension at least three.
The endpoints allowed here are exactly `1 ≤ q < 2d/(d−2)`. -/
theorem isCompactOperator_subcriticalInclusion (hd : 2 < (d : ℝ))
    (hq : q < ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2))) :
    IsCompactOperator (subcriticalInclusion hΩ hb hd hq) := by
  let r := ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2))
  let : Fact (1 ≤ r) := ⟨(Fact.out : 1 ≤ q).trans hq.le⟩
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let T := criticalInclusion hΩ hd (q := r) rfl
  let K := closure (toL2 hΩ '' Metric.closedBall (0 : H10 hΩ) 1)
  refine ⟨{y | eLpNorm y r (volume.restrict Ω) ≤ 1 ∧ ∃ z ∈ K, y =ᵐ[volume.restrict Ω] z},
    isCompact_subcritical_classes hq ENNReal.ofReal_ne_top K (isCompact_closure_image_closedBall hΩ hb 1)
      ENNReal.one_ne_top, ?_⟩
  have hnear : ∀ᶠ u in 𝓝 (0 : H10 hΩ), T u ∈ Metric.closedBall 0 1 := by
    have h := T.continuous.tendsto (0 : H10 hΩ)
    rw [map_zero] at h
    exact h (Metric.closedBall_mem_nhds _ zero_lt_one)
  filter_upwards [Metric.closedBall_mem_nhds (0 : H10 hΩ) zero_lt_one, hnear] with u hu hTu
  have hmem := subcriticalInclusion_ae hΩ hb hd hq u
  refine ⟨?_, toL2 hΩ u, subset_closure ⟨u, hu, rfl⟩, hmem⟩
  rw [eLpNorm_congr_ae (hmem.trans (criticalInclusion_ae hΩ hd (q := r) rfl u).symm),
    ← Lp.eNorm_def, ← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by simpa only [Metric.mem_closedBall, dist_zero_right] using hTu)

end H10
end PDELib.FunctionSpaces.Sobolev
