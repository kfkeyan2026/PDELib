module

/-
Extracted for PDELib from MultiPeak/LEMultipeaks/Forward/ProjectedPriorFixedPointContinuity.lean.
The original statement and proof are retained, with namespace adaptation.
See inventory/sources.tsv for sources, credits and licensing.
-/
public import Mathlib.Tactic
public import Mathlib.Analysis.Normed.Group.Uniform

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology
namespace PDELib.Perturbation.FixedPointContinuity
variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]

/-- Fixed points of uniformly contracting maps have a quantitative stability
bound. Only the maps are varied; continuity of their fixed points is proved. -/
theorem half_contraction_fixed_point_distance
    {T S : E → E} {w z : E} {r : ℝ} (hw : ‖w‖ ≤ r) (hz : ‖z‖ ≤ r)
    (hTw : T w=w) (hSz : S z=z)
    (hT : ∀ a b : E, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖T a-T b‖ ≤ (1/2)*‖a-b‖) :
    ‖w-z‖ ≤ 2*‖T z-S z‖ := by
  have htri : ‖w-z‖ ≤ ‖T w-T z‖+‖T z-S z‖ := by
    simpa only [hTw,hSz,sub_add_sub_cancel] using norm_add_le (T w-T z) (T z-S z)
  have hh := hT w z hw hz
  linarith

theorem fixed_points_continuousAt_of_half_contraction
    {T : X → E → E} {w : X → E} {r : ℝ} {t₀ : X}
    (hw : ∀ t, ‖w t‖ ≤ r) (hfix : ∀ t, T t (w t)=w t)
    (hT : ∀ t a b, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖T t a-T t b‖ ≤ (1/2)*‖a-b‖)
    (hcont : ContinuousAt (fun t => T t (w t₀)) t₀) : ContinuousAt w t₀ := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun t => 2*‖T t (w t₀)-T t₀ (w t₀)‖) (𝓝 t₀) (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      (hcont.tendsto.sub (tendsto_const_nhds (x:=T t₀ (w t₀)))).norm.const_mul 2
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun t => half_contraction_fixed_point_distance (hw t) (hw t₀) (hfix t) (hfix t₀) (hT t)) hlim

end PDELib.Perturbation.FixedPointContinuity

