module

public import PDELib.FunctionSpaces.Sobolev.CriticalEmbedding
public import Mathlib.Analysis.Normed.Operator.Banach

/-! # Bounded Sobolev inclusions obtained from almost-everywhere representatives

The graph of the change of exponent is closed. Convergence in the source and
target implies two limits in measure of a single sequence of functions. 
将零迹函数的临界 Sobolev 估计落实为函数值空间之间的连续线性嵌入。
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PDELib.FunctionSpaces.Sobolev

section Exponent
variable {X V : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  (j : V →L[ℝ] Lp ℝ p μ) (hm : ∀ u, MemLp (j u) q μ)

/-- Reinterpret the same almost-everywhere representatives in a different `Lp` space. -/
def changeExponent : V →L[ℝ] Lp ℝ q μ := by
  let g (u : V) := (hm u).toLp (j u)
  have hval (u : V) : g u =ᵐ[μ] j u := (hm u).coeFn_toLp
  let T : V →ₗ[ℝ] Lp ℝ q μ := {
    toFun := g
    map_add' := fun u v => by
      apply Lp.ext
      refine (hval _).trans ?_
      rw [map_add]
      exact (Lp.coeFn_add _ _).trans (((hval u).add (hval v)).symm.trans (Lp.coeFn_add _ _).symm)
    map_smul' := fun c u => by
      apply Lp.ext
      refine (hval _).trans ?_
      rw [map_smul]
      exact (Lp.coeFn_smul _ _).trans (((hval u).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm)
  }
  apply ContinuousLinearMap.ofSeqClosedGraph (g := T)
  intro seq x y hx hy
  apply Lp.ext
  have h := tendstoInMeasure_of_tendsto_Lp ((j.continuous.tendsto x).comp hx)
  exact (tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hy)
    (h.congr_left (fun n => (hval (seq n)).symm))).trans (hval x).symm

theorem changeExponent_ae (u : V) : changeExponent j hm u =ᵐ[μ] j u := (hm u).coeFn_toLp

theorem changeExponent_injective (hj : Function.Injective j) :
    Function.Injective (changeExponent j hm) := by
  intro u v he
  apply hj
  apply Lp.ext
  exact (changeExponent_ae j hm u).symm.trans (he ▸ changeExponent_ae j hm v)

end Exponent

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)

/-- The critical bounded linear inclusion of the norm-closed zero-trace graph. -/
def W01p.criticalInclusion {p : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ q)]
    (hp : 1 ≤ p) (hpd : p < (d : ℝ)) (hq : q = ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) :
    W01p (ENNReal.ofReal p) hΩ →L[ℝ] DomainLp q Ω :=
  changeExponent (V := W01p (ENNReal.ofReal p) hΩ) (μ := volume.restrict Ω) (p := ENNReal.ofReal p) (q := q) (W01p.toLp (ENNReal.ofReal p) hΩ) (fun u => by
    rw [hq]
    exact W01p.memLp_critical hΩ hp hpd u)

/-- `H¹₀(Ω)` admits a bounded linear inclusion for the critical exponent `2d/(d−2)`. -/
def H10.criticalInclusion {q : ℝ≥0∞} [Fact (1 ≤ q)] (hd : 2 < (d : ℝ))
    (hq : q = ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2))) :
    H10 hΩ →L[ℝ] DomainLp q Ω :=
  changeExponent (V := H10 hΩ) (μ := volume.restrict Ω) (p := 2) (q := q) (H10.toL2 hΩ) (fun u => by
    have hf : MemW01p (ENNReal.ofReal 2) (H10.toL2 hΩ u) Ω := by simpa using u.memH01 hΩ
    rw [hq]
    exact hf.memLp_critical hΩ (by norm_num) hd)

theorem H10.criticalInclusion_ae {q : ℝ≥0∞} [Fact (1 ≤ q)] (hd : 2 < (d : ℝ))
    (hq : q = ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2))) (u : H10 hΩ) :
    H10.criticalInclusion hΩ hd hq u =ᵐ[volume.restrict Ω] H10.toL2 hΩ u :=
  (show MemLp (H10.toL2 hΩ u) q (volume.restrict Ω) by
    have hf : MemW01p (ENNReal.ofReal 2) (H10.toL2 hΩ u) Ω := by simpa using u.memH01 hΩ
    rw [hq]; exact hf.memLp_critical hΩ (by norm_num) hd).coeFn_toLp

end PDELib.FunctionSpaces.Sobolev
