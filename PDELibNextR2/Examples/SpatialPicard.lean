module

public import PDELib.Perturbation.PicardExpansion
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic

/-! # Signed parameter differentiation of the nonlinear Picard solution -/
@[expose] public noncomputable section
open Filter Set
open scoped Topology NNReal
namespace PDELib.Examples.SpatialPicard

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A branch for u = ε R(u), its signed derivative at zero, and every
a priori Picard error. Values outside the certified parameter interval are
unconstrained. -/
theorem exists_branch [CompleteSpace X] (R : X → X) {K : ℝ≥0} (hR : LipschitzWith K R) :
    ∃ u : ℝ → X, u 0 = 0 ∧ HasDerivAt u (R 0) 0 ∧ ∀ ε : ℝ, ‖ε‖₊ * K < 1 →
      u ε = ε • R (u ε) ∧ (∀ v, v = ε • R v → v = u ε) ∧
      ∀ n : ℕ, dist ((fun x => ε • R x)^[n] 0) (u ε) ≤
        (|ε| * (K : ℝ)) ^ n * (|ε| * ‖R 0‖) / (1 - |ε| * (K : ℝ)) := by
  classical
  have sol (ε : ℝ) (hs : ‖ε‖₊ * K < 1) := PDELib.Perturbation.Expansion.nonlinear_picard R 0 hR ε hs
  let u (ε : ℝ) := if hs : ‖ε‖₊ * K < 1 then (sol ε hs).choose else 0
  have spec (ε : ℝ) (hs : ‖ε‖₊ * K < 1) :
      u ε = ε • R (u ε) ∧ (∀ v, v = ε • R v → v = u ε) ∧
      ∀ n : ℕ, dist ((fun x => ε • R x)^[n] 0) (u ε) ≤
        (|ε| * (K : ℝ)) ^ n * (|ε| * ‖R 0‖) / (1 - |ε| * (K : ℝ)) := by
    simpa [u,hs] using (sol ε hs).choose_spec
  have h0 : u 0 = 0 := by simpa using (spec 0 (by simp)).1
  have small : ∀ᶠ ε : ℝ in 𝓝 0, ‖ε‖₊ * K < 1 :=
    (continuous_nnNorm.mul continuous_const).continuousAt.eventually (gt_mem_nhds (by simp))
  have bound : ∀ᶠ ε : ℝ in 𝓝 0, ‖u ε‖ ≤ |ε| * ‖R 0‖ / (1 - |ε| * (K : ℝ)) := by
    filter_upwards [small] with ε hs
    simpa using (spec ε hs).2.2 0
  have ht : Tendsto u (𝓝 0) (𝓝 0) := by
    apply squeeze_zero_norm' bound
    have lim : ContinuousAt (fun ε : ℝ => |ε| * ‖R 0‖ / (1 - |ε| * (K : ℝ))) 0 := by fun_prop (disch := norm_num)
    simpa using lim.tendsto
  refine ⟨u,h0,?_,spec⟩
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply ((hR.continuous.continuousAt.tendsto.comp ht).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [small.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hs hn
  have he : ε ≠ 0 := hn
  simp only [Function.comp_apply, zero_add, h0, sub_zero]
  conv_rhs => rw [(spec ε hs).1, inv_smul_smul₀ he]

end PDELib.Examples.SpatialPicard
