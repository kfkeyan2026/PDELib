import PDELibNextR21.Bubble.WeakODEConvolution
import PDELibNextR21.Bubble.WeakODEPrimitive
import PDELibNextR21.Bubble.WeakODEAffine

/-!
# Continuous one-dimensional weak equations and actual derivatives

Original private PDELib R21 proofs, 2026. Implementation: /root.
Uses the actual R21 twice-integrated primitive and local weak equation, with
Mathlib compact-support integration. Prior authors and notices are retained.
For the commissioning researcher's personal scientific use.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PDELibNextR21.WeakODERegularity
open WeakODEConvolution WeakODEPrimitive

/-- Subtract the actual twice primitive from the actual weak solution.
All integrability needed for subtraction is proved from compact test support. -/
theorem sub_primitive {u f : ℝ → ℝ} {T : ℝ}
    (hu : Continuous u) (hf : Continuous f) (hw : WeakSecondOn u f T) (a : ℝ) :
    WeakSecondOn (fun t => u t-second a f t) (fun _ => 0) T := by
  intro η hη hs hsub
  have hη' : ContDiff ℝ 1 (deriv η) := hη.deriv'
  have hcη : Continuous (deriv (deriv η)) := hη'.continuous_deriv (by norm_num)
  have Iu : Integrable (fun t => deriv (deriv η) t*u t) :=
    (hcη.mul hu).integrable_of_hasCompactSupport hs.deriv.deriv.mul_right
  have IP : Integrable (fun t => deriv (deriv η) t*second a f t) :=
    (hcη.mul (second_contDiff a hf).continuous).integrable_of_hasCompactSupport
      hs.deriv.deriv.mul_right
  have HP : (∫ t, deriv (deriv η) t*second a f t) = ∫ t, η t*f t := by
    simpa only [mul_comm] using second_weak a hf hη hs
  simp only [mul_sub]
  rw [integral_sub Iu IP, hw η hη hs hsub, HP, sub_self]
  simp

/-- The weak equation determines a genuine double primitive up to an affine
function throughout the open half-line. The affine ambiguity is proved by
local mollification, not supplied as a representation hypothesis. -/
theorem representation {u f : ℝ → ℝ} {T : ℝ}
    (hu : Continuous u) (hf : Continuous f) (hw : WeakSecondOn u f T) :
    ∃ a b : ℝ, ∀ x < T, u x = second 0 f x + a*x+b := by
  obtain ⟨a,b,hab⟩ := WeakODEAffine.affine_of_weak_zero
    (hu.sub (second_contDiff 0 hf).continuous) (sub_primitive hu hf hw 0)
  refine ⟨a,b,?_⟩
  intro x hx
  have H := hab x hx
  simp only [Pi.sub_apply] at H
  linarith

/-- A continuous distributional solution with continuous load is C² inside
the actual domain; no boundary derivative is asserted. -/
theorem contDiffOn {u f : ℝ → ℝ} {T : ℝ}
    (hu : Continuous u) (hf : Continuous f) (hw : WeakSecondOn u f T) :
    ContDiffOn ℝ 2 u (Iio T) := by
  obtain ⟨a,b,hab⟩ := representation hu hf hw
  exact (((second_contDiff 0 hf).add (contDiff_const.mul contDiff_id)).add
    contDiff_const).contDiffOn.congr hab

theorem hasDerivAt {u f : ℝ → ℝ} {T t : ℝ}
    (hu : Continuous u) (hf : Continuous f) (hw : WeakSecondOn u f T)
    (ht : t<T) : HasDerivAt u (deriv u t) t :=
  (((contDiffOn hu hf hw) t ht).contDiffAt (isOpen_Iio.mem_nhds ht)).differentiableAt
    (by norm_num) |>.hasDerivAt

/-- The actual derivative of the actual derivative equals the original weak
load at every interior point. -/
theorem hasSecondDerivAt {u f : ℝ → ℝ} {T t : ℝ}
    (hu : Continuous u) (hf : Continuous f) (hw : WeakSecondOn u f T)
    (ht : t<T) : HasDerivAt (deriv u) (f t) t := by
  obtain ⟨a,b,hab⟩ := representation hu hf hw
  let v : ℝ → ℝ := fun x => second 0 f x+a*x+b
  have E : u =ᶠ[𝓝 t] v := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with x hx
    exact hab x hx
  have D : ∀ x, HasDerivAt v (first 0 f x+a) x := by
    intro x
    simpa [v] using ((second_hasDerivAt 0 hf x).add
      ((hasDerivAt_id x).const_mul a)).add_const b
  have DE : deriv v = fun x => first 0 f x+a := funext fun x => (D x).deriv
  have DD : HasDerivAt (deriv v) (f t) t := by
    rw [DE]
    exact (first_hasDerivAt 0 hf t).add_const a
  exact DD.congr_of_eventuallyEq E.deriv

end PDELibNextR21.WeakODERegularity
