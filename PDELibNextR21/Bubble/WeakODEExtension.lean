import PDELibNextR21.Bubble.WeakODEConvolution
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Actual constant extension for local weak second-order equations

Original private PDELib R21 proofs, 2026; implementation: weak_ode_r21.
The function is frozen at its endpoint value outside the closed half-line.
Continuity and transfer of the weak identity are proved, not assumed.
Mathlib continuity and derivative-support lemmas retain their original authors.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PDELibNextR21.WeakODEExtension
open WeakODEConvolution

/-- The actual constant continuation beyond the outer endpoint. -/
def extension (T : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := u (min x T)

theorem extension_continuous {T : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Iic T)) : Continuous (extension T u) :=
  hu.comp_continuous (continuous_id.min continuous_const) (fun x => min_le_right x T)

theorem extension_eq {T x : ℝ} {u : ℝ → ℝ} (hx : x≤T) :
    extension T u x=u x := by simp only [extension,min_eq_left hx]

/-- Original and extended functions have the same genuine germ at each
interior point, so actual derivatives can subsequently be transported. -/
theorem extension_eventuallyEq {T x : ℝ} {u : ℝ → ℝ} (hx : x<T) :
    extension T u =ᶠ[𝓝 x] u := by
  filter_upwards [gt_mem_nhds hx] with y hy
  exact extension_eq hy.le

/-- The distributional equation depends only on the functions inside its
actual test domain; both test derivatives vanish off the same support. -/
theorem weak_congr {u v f g : ℝ → ℝ} {T : ℝ}
    (hu : EqOn u v (Iio T)) (hf : EqOn f g (Iio T))
    (hw : WeakSecondOn u f T) : WeakSecondOn v g T := by
  intro φ hφ hc hs
  have hl : (∫ y,deriv (deriv φ) y*v y)=(∫ y,deriv (deriv φ) y*u y) := by
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y<T
    · rw [hu hy]
    · have he : deriv (deriv φ) y=0 := image_eq_zero_of_notMem_tsupport
        (fun h => hy (hs (tsupport_deriv_subset
          (tsupport_deriv_subset h))))
      rw [he,zero_mul,zero_mul]
  have hr : (∫ y,φ y*f y)=(∫ y,φ y*g y) := by
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y<T
    · rw [hf hy]
    · have he : φ y=0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))
      rw [he,zero_mul,zero_mul]
  exact hl.trans ((hw φ hφ hc hs).trans hr)

/-- Actual constant continuation preserves every compact local weak test. -/
theorem extension_weak {u f : ℝ → ℝ} {T : ℝ} (hw : WeakSecondOn u f T) :
    WeakSecondOn (extension T u) (extension T f) T :=
  weak_congr (fun _ hx => (extension_eq hx.le).symm)
    (fun _ hx => (extension_eq hx.le).symm) hw

end PDELibNextR21.WeakODEExtension
