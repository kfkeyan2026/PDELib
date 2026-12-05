module

public import PDELib.FunctionSpaces.Sobolev.Embedding
public import PDELib.FunctionSpaces.Sobolev.ZeroTraceLp

/-! # Critical Sobolev embedding for zero-trace functions on open sets

The defining smooth approximants of `W¹ᵖ₀(Ω)` and their derivatives vanish off
`Ω`. Zero extension thus preserves their convergence to the zero-extended
function and its weak gradient. This yields the dimension-only Sobolev constant
on any open domain, without boundedness or boundary regularity assumptions. 
证明零迹 Sobolev 空间的临界指数估计。
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PDELib.FunctionSpaces.Sobolev

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
/-- Zero extension of the limit of functions supported inside the set preserves
the norm of the approximation error. -/
private theorem zeroExtension_error {Ω : Set E} (hΩ : MeasurableSet Ω) {v : E → ℝ}
    (hv : tsupport v ⊆ Ω) (f : E → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x => v x - Ω.indicator f x) p volume =
      eLpNorm (fun x => v x - f x) p (volume.restrict Ω) := by
  have heq : (fun x => v x - Ω.indicator f x) = Ω.indicator (fun x => v x - f x) := by
    funext x
    by_cases hx : x ∈ Ω
    · simp [hx]
    · have hz : v x = 0 := Function.notMem_support.mp (fun h => hx (hv (subset_tsupport v h)))
      simp [hx, hz]
  rw [heq, eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet]

/-- The critical gradient inequality for a distributional weak gradient of
a zero-trace Sobolev representative. The bound holds for every choice of witness. -/
theorem MemW01p.critical_estimate {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ}
    (hp : 1 ≤ p) (hpd : p < (d : ℝ)) {f : E → ℝ}
    (hf : MemW01p (ENNReal.ofReal p) f Ω) (w : W1pWitness (ENNReal.ofReal p) f Ω) :
    eLpNorm f (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) (volume.restrict Ω) ≤
      ENNReal.ofReal (Embedding.CGns d p) *
        eLpNorm (fun x => ‖w.weakGrad x‖) (ENNReal.ofReal p) (volume.restrict Ω) := by
  obtain ⟨v, φ, hs, hc, hsub, hfun, hgrad⟩ := hf.2
  let G := Ω.indicator v.weakGrad
  have hcoord (i : Fin d) : (fun x => G x i) = Ω.indicator (fun x => v.weakGrad x i) := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [G, hx]
  have hnorm : (fun x => ‖G x‖) = Ω.indicator (fun x => ‖v.weakGrad x‖) := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [G, hx]
  have h := Embedding.sobolev_of_approx hp hpd (u := Ω.indicator f) (G := G)
    ((aestronglyMeasurable_indicator_iff hΩ.measurableSet).mpr v.memLp.aestronglyMeasurable)
    (fun i => hcoord i ▸ (aestronglyMeasurable_indicator_iff hΩ.measurableSet).mpr
      (v.weakGrad_component_memLp i).aestronglyMeasurable) φ hs hc
    (by simpa only [zeroExtension_error hΩ.measurableSet (hsub _)] using hfun)
    (fun i => by
      have hG (x : E) : G x i = Ω.indicator (fun y => v.weakGrad y i) x := congrFun (hcoord i) x
      simp_rw [hG, zeroExtension_error hΩ.measurableSet
        ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ))).trans (hsub _))]
      exact hgrad i)
  rw [hnorm, eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet] at h
  exact h.trans_eq (congrArg _ (eLpNorm_congr_ae ((v.weakGrad_ae_eq w hΩ).fun_comp norm)))

/-- Membership of the actual domain representative at the critical exponent. -/
theorem MemW01p.memLp_critical {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ}
    (hp : 1 ≤ p) (hpd : p < (d : ℝ)) {f : E → ℝ}
    (hf : MemW01p (ENNReal.ofReal p) f Ω) :
    MemLp f (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) (volume.restrict Ω) := by
  let w := hf.1.someWitness
  exact (hf.critical_estimate hΩ hp hpd w).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top w.weakGrad_norm_memLp.eLpNorm_lt_top)

/-- The norm-closed graph space `W¹ᵖ₀(Ω)` embeds at the critical exponent. -/
theorem W01p.memLp_critical {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) (hpd : p < (d : ℝ))
    (u : W01p (ENNReal.ofReal p) hΩ) :
    MemLp (W01p.toLp (ENNReal.ofReal p) hΩ u)
      (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) (volume.restrict Ω) :=
  (u.memW01p _ hΩ).memLp_critical hΩ hp hpd

/-- Every `H¹₀` class on a three-dimensional open set has an `L⁶` representative. -/
theorem H10.memLp_six {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω) (u : H10 hΩ) :
    MemLp (H10.toL2 hΩ u) 6 (volume.restrict Ω) := by
  have hp : MemW01p (ENNReal.ofReal 2) (H10.toL2 hΩ u) Ω := by
    simpa using u.memH01 hΩ
  convert hp.memLp_critical hΩ (by norm_num) (by norm_num) using 1
  norm_num

end PDELib.FunctionSpaces.Sobolev
