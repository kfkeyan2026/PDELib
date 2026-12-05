import PDELibNextR21.Bubble.WeakODEExtension
import PDELibNextR21.Bubble.WeakODERegularity

/-!
# Local continuous weak ODE regularity with arbitrary exterior values

Original private PDELib R21 proofs, 2026; implementation: weak_ode_r21.
Actual constant continuation and actual mollifier regularity remove all
continuity and differentiability assumptions outside the open test domain.
The real derivative is transported through a proved neighborhood equality.
Inherited Mathlib/DifferentialGeometry authors and provenance are retained.
Personal scientific use only; no publication or external transmission.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PDELibNextR21.WeakODELocal
open WeakODEConvolution WeakODEExtension

/-- Only closed-half-line continuity is required; exterior values are arbitrary. -/
theorem contDiffOn {u f : ℝ → ℝ} {T : ℝ}
    (hu : ContinuousOn u (Iic T)) (hf : ContinuousOn f (Iic T))
    (hw : WeakSecondOn u f T) : ContDiffOn ℝ 2 u (Iio T) := by
  have H := WeakODERegularity.contDiffOn (extension_continuous hu)
    (extension_continuous hf) (extension_weak hw)
  exact H.congr (fun x hx => (extension_eq hx.le).symm)

theorem hasDerivAt {u f : ℝ → ℝ} {T t : ℝ}
    (hu : ContinuousOn u (Iic T)) (hf : ContinuousOn f (Iic T))
    (hw : WeakSecondOn u f T) (ht : t<T) : HasDerivAt u (deriv u t) t :=
  (((contDiffOn hu hf hw) t ht).contDiffAt (isOpen_Iio.mem_nhds ht)).differentiableAt
    (by norm_num) |>.hasDerivAt

/-- The actual second derivative equals the actual weak load at every interior
point, with no derivative assumed at or beyond the endpoint. -/
theorem hasSecondDerivAt {u f : ℝ → ℝ} {T t : ℝ}
    (hu : ContinuousOn u (Iic T)) (hf : ContinuousOn f (Iic T))
    (hw : WeakSecondOn u f T) (ht : t<T) : HasDerivAt (deriv u) (f t) t := by
  have H := WeakODERegularity.hasSecondDerivAt (extension_continuous hu)
    (extension_continuous hf) (extension_weak hw) ht
  rw [extension_eq ht.le] at H
  exact H.congr_of_eventuallyEq (extension_eventuallyEq ht).symm.deriv

/-- Restrict the actual weak test domain to a smaller half-line. -/
theorem restrict_weak {u f : ℝ → ℝ} {S T : ℝ} (hw : WeakSecondOn u f T)
    (hST : S≤T) : WeakSecondOn u f S := by
  intro η hη hc hs
  exact hw η hη hc (hs.trans (fun _ hx => lt_of_lt_of_le hx hST))

/-- No endpoint continuity is needed for interior regularity either: apply the
proved closed-half-line result below each interior point's larger cutoff. -/
theorem contDiffOn_open {u f : ℝ → ℝ} {T : ℝ}
    (hu : ContinuousOn u (Iio T)) (hf : ContinuousOn f (Iio T))
    (hw : WeakSecondOn u f T) : ContDiffOn ℝ 2 u (Iio T) := by
  intro t ht
  change t<T at ht
  let S := (t+T)/2
  have htS : t<S := by dsimp [S];linarith
  have hST : S<T := by dsimp [S];linarith
  have hsub : Iic S ⊆ Iio T := fun _ hx => hx.trans_lt hST
  exact ((contDiffOn (hu.mono hsub) (hf.mono hsub)
    (restrict_weak hw hST.le)) t htS).contDiffAt
    (isOpen_Iio.mem_nhds htS) |>.contDiffWithinAt

theorem hasDerivAt_open {u f : ℝ → ℝ} {T t : ℝ}
    (hu : ContinuousOn u (Iio T)) (hf : ContinuousOn f (Iio T))
    (hw : WeakSecondOn u f T) (ht : t<T) : HasDerivAt u (deriv u t) t :=
  (((contDiffOn_open hu hf hw) t ht).contDiffAt (isOpen_Iio.mem_nhds ht)).differentiableAt
    (by norm_num) |>.hasDerivAt

theorem hasSecondDerivAt_open {u f : ℝ → ℝ} {T t : ℝ}
    (hu : ContinuousOn u (Iio T)) (hf : ContinuousOn f (Iio T))
    (hw : WeakSecondOn u f T) (ht : t<T) : HasDerivAt (deriv u) (f t) t := by
  let S := (t+T)/2
  have htS : t<S := by dsimp [S];linarith
  have hST : S<T := by dsimp [S];linarith
  have hsub : Iic S ⊆ Iio T := fun _ hx => hx.trans_lt hST
  exact hasSecondDerivAt (hu.mono hsub) (hf.mono hsub) (restrict_weak hw hST.le) htS

end PDELibNextR21.WeakODELocal
