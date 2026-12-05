import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Actual L¹ translation continuity for planar convolution kernels

Original private PDELib R26 proof by OpenAI Codex /l1_translation_rebuild.
This directly reuses Yury Kudryashov's Mathlib theorem on continuous composition
of Lᵖ functions with measure-preserving continuous maps, along with Mathlib's
Haar reflection/translation invariance and the actual Bochner L¹ norm identity.
No regularity or translation-continuity hypothesis is imposed on the kernel
beyond genuine integrability. All Mathlib authorship and notices are retained.
Personal research use only; no external distribution or transmission.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace PDELibNextR26.L1Translation

/-- Reflection followed by translation is a continuous planar map. -/
def reflectedTranslation (x : ℂ) : C(ℂ, ℂ) :=
  ⟨fun t => x - t, continuous_const.sub continuous_id⟩

/-- The actual family is continuous in the compact-open topology. -/
theorem continuous_reflectedTranslation : Continuous reflectedTranslation := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.sub continuous_snd

/-- An integrable kernel's reflected translates vary continuously in genuine L¹. -/
theorem continuous_toL1_sub_left {k : ℂ → ℝ} (hk : Integrable k) :
    Continuous (fun x : ℂ =>
      (hk.comp_sub_left x).toL1
        (fun t => k (x - t))) := by
  change Continuous (fun x : ℂ =>
    Lp.compMeasurePreserving (reflectedTranslation x)
      (volume.measurePreserving_sub_left x) (hk.toL1 k))
  exact continuous_const.compMeasurePreservingLp continuous_reflectedTranslation
    (fun x => volume.measurePreserving_sub_left x) (by simp)

/-- Translation continuity written as the actual integral of kernel differences. -/
theorem integral_norm_sub_left_tendsto {k : ℂ → ℝ} (hk : Integrable k) (y : ℂ) :
    Tendsto (fun x : ℂ => ∫ t, ‖k (x - t) - k (y - t)‖) (𝓝 y) (𝓝 0) := by
  let F := fun x : ℂ =>
    (hk.comp_sub_left x).toL1
      (fun t => k (x - t))
  have hF : Continuous F := continuous_toL1_sub_left hk
  have heq (x : ℂ) : dist (F x) (F y) = ∫ t, ‖k (x - t) - k (y - t)‖ := by
    rw [dist_eq_norm]
    change ‖((hk.comp_sub_left x).sub
      (hk.comp_sub_left y)).toL1
        (fun t => k (x - t) - k (y - t))‖ = _
    exact L1.norm_of_fun_eq_integral_norm _
  have hlim : Tendsto (fun x => dist (F x) (F y)) (𝓝 y) (𝓝 (dist (F y) (F y))) :=
    (hF.tendsto y).dist tendsto_const_nhds
  rw [dist_self] at hlim
  simpa only [heq] using hlim

end PDELibNextR26.L1Translation
