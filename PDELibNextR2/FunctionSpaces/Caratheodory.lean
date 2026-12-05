module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

/-! # Spatially varying Lipschitz superposition operators on L²

Measurability in space for each scalar value and uniform scalar Lipschitz
continuity outside a single null set suffice. The value at zero can be any L²
function. All statements refer to the original pointwise reaction almost
everywhere, including when arbitrary representatives are used. -/
@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace PDELib.FunctionSpaces

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A spatially measurable reaction with a uniform scalar Lipschitz constant
almost everywhere and a square-integrable value at zero. -/
structure Caratheodory (μ : Measure α) (L : ℝ≥0) where
  reaction : α → ℝ → ℝ
  measurable_section : ∀ s, Measurable (fun x => reaction x s)
  lipschitz_ae : ∀ᵐ x ∂μ, LipschitzWith L (reaction x)
  atZero : MemLp (fun x => reaction x 0) 2 μ

namespace Caratheodory
variable {L : ℝ≥0} (F : Caratheodory μ L)

/-- Evaluation on a measurable state is measurable up to null sets. -/
theorem measurable_comp {v : α → ℝ} (hv : AEMeasurable v μ) :
    AEMeasurable (fun x => F.reaction x (v x)) μ := by
  classical
  obtain ⟨s, hae, hs, hl⟩ := F.lipschitz_ae.exists_measurable_mem
  let G (r : ℝ) (x : α) := if x ∈ s then F.reaction x r else 0
  have hm : Measurable (Function.uncurry G) :=
    measurable_uncurry_of_continuous_of_measurable (fun x => by
      by_cases hx : x ∈ s
      · simpa [G, hx] using (hl x hx).continuous
      · simp [G, hx, continuous_const]) (fun r => (F.measurable_section r).ite hs measurable_const)
  have h := hm.comp_aemeasurable (hv.prodMk aemeasurable_id)
  apply h.congr
  filter_upwards [hae] with x hx
  simp [G, Function.uncurry, hx]

/-- The L² growth estimate follows from the scalar Lipschitz bound after
subtracting the spatially varying value at zero. -/
theorem memLp_comp {v : α → ℝ} (hv : MemLp v 2 μ) :
    MemLp (fun x => F.reaction x (v x)) 2 μ := by
  have hdiff : MemLp (fun x => F.reaction x (v x) - F.reaction x 0) 2 μ := by
    apply hv.of_le_mul ((F.measurable_comp hv.aemeasurable).sub (F.measurable_section 0).aemeasurable).aestronglyMeasurable
    filter_upwards [F.lipschitz_ae] with x hx
    simpa only [Pi.sub_apply, ← dist_eq_norm, dist_zero_right] using hx.dist_le_mul (v x) 0
  exact (hdiff.add F.atZero).ae_eq (Eventually.of_forall fun x => sub_add_cancel _ _)

/-- The Nemytskii operator induced on almost-everywhere equivalence classes. -/
def onL2 (v : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (F.memLp_comp (Lp.memLp v)).toLp _

theorem coe_onL2 (v : Lp ℝ 2 μ) :
    ⇑(F.onL2 v) =ᵐ[μ] fun x => F.reaction x (v x) := MemLp.coeFn_toLp _

theorem lipschitz_onL2 : LipschitzWith L F.onL2 := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  simp only [dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (F.onL2 v) (F.onL2 w), Lp.coeFn_sub v w,
    F.coe_onL2 v, F.coe_onL2 w, F.lipschitz_ae] with x hz hsub hv hw hx
  simpa only [hz, hsub, Pi.sub_apply, hv, hw, ← dist_eq_norm] using hx.dist_le_mul (v x) (w x)

theorem onL2_zero : F.onL2 0 = F.atZero.toLp _ := by
  apply Lp.ext
  filter_upwards [F.coe_onL2 0, Lp.coeFn_zero ℝ 2 μ, F.atZero.coeFn_toLp] with x h hz h0
  rw [h, h0, hz]
  rfl

/-- A bounded, spatially varying coefficient multiplying a sine nonlinearity,
with independent L² forcing. The coefficient bounds are only almost everywhere. -/
def sine (a g : α → ℝ) (ha : Measurable a) (hg : Measurable g)
    (hL : ∀ᵐ x ∂μ, |a x| ≤ L) (h0 : MemLp g 2 μ) : Caratheodory μ L where
  reaction x s := g x + a x * Real.sin s
  measurable_section s := hg.add (ha.mul_const _)
  lipschitz_ae := by
    filter_upwards [hL] with x hx
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    exact mul_le_mul hx (Real.abs_sin_sub_sin_le s t) (abs_nonneg _) L.2
  atZero := by simpa using h0

end Caratheodory
end PDELib.FunctionSpaces
