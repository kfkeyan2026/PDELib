import PDELibNextR21.Bubble.WeakODEConvolution

/-!
# The continuous local weak affine kernel

Original private PDELib R21 proofs, 2026; implementation: weak_ode_r21.
Actual compact mollification of a continuous function satisfies the local
classical second-order equation. Its affine three-point identities pass to the
pointwise limit; no derivative or representation of the original function is
assumed. Mathlib and accepted DifferentialGeometry authors are acknowledged.
Personal scientific use only; no publication or external transmission.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Convolution
namespace PDELibNextR21.WeakODEAffine
open WeakODEConvolution

/-- The classical affine kernel on an open half-line. -/
theorem affine_of_second_zero {u : ℝ → ℝ} {T : ℝ}
    (hu : ContDiff ℝ 2 u) (hzero : ∀ x<T, deriv (deriv u) x=0) :
    ∃ a b : ℝ, ∀x<T, u x=a*x+b := by
  obtain ⟨a,ha⟩ := isOpen_Iio.exists_is_const_of_deriv_eq_zero
    (convex_Iio T).isPreconnected hu.differentiable_deriv_two.differentiableOn
    (fun x hx => hzero x hx)
  have hd : Differentiable ℝ (fun x => u x-a*x) :=
    (hu.differentiable (by norm_num)).sub (by fun_prop)
  obtain ⟨b,hb⟩ := isOpen_Iio.exists_is_const_of_deriv_eq_zero
    (convex_Iio T).isPreconnected hd.differentiableOn (by
      intro x hx
      have H : HasDerivAt (fun x => u x-a*x) (deriv u x-a) x :=
        ((hu.differentiable (by norm_num) x).hasDerivAt).sub
          (by simpa using (hasDerivAt_id x).const_mul a)
      rw [H.deriv,ha x hx]
      simp)
  exact ⟨a,b,fun x hx => by have H:=hb x hx; linarith⟩

/-- A concrete sequence of compact normalized smoothing kernels. -/
def mollifier (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨(1/((n:ℝ)+1))/2,1/((n:ℝ)+1),by positivity,half_lt_self (by positivity)⟩

def smooth (u : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  (mollifier n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] u

theorem smooth_contDiff {u : ℝ → ℝ} (hu : Continuous u) (n : ℕ) :
    ContDiff ℝ 2 (smooth u n) :=
  (mollifier n).hasCompactSupport_normed.contDiff_convolution_left _
    (mollifier n).contDiff_normed hu.locallyIntegrable

theorem radius_tendsto : Tendsto (fun n => (mollifier n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem smooth_tendsto {u : ℝ → ℝ} (hu : Continuous u) (x : ℝ) :
    Tendsto (fun n => smooth u n x) atTop (𝓝 (u x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous radius_tendsto hu x

/-- Every actual mollification of a weakly affine function is affine strictly
inside the endpoint reduced by the actual kernel radius. -/
theorem smooth_affine {u : ℝ → ℝ} {T : ℝ}
    (hu : Continuous u) (hw : WeakSecondOn u (fun _ => 0) T) (n : ℕ) :
    ∃ a b : ℝ, ∀x<T-(mollifier n).rOut, smooth u n x=a*x+b := by
  apply affine_of_second_zero (smooth_contDiff hu n)
  intro x hx
  have H := bump_second hu.locallyIntegrable hw (mollifier n) hx
  simpa [smooth, convolution_def] using H

/-- A genuine three-point identity obtained by a limit of actual smooth
solutions, not an affine representation supplied as a hypothesis. -/
theorem three_point {u : ℝ → ℝ} {T x y z : ℝ}
    (hu : Continuous u) (hw : WeakSecondOn u (fun _ => 0) T)
    (hx : x<T) (hy : y<T) (hz : z<T) :
    (u z-u x)*(y-x)=(u y-u x)*(z-x) := by
  let ε := min (T-x) (min (T-y) (T-z))
  have hε : 0<ε := lt_min (sub_pos.mpr hx) (lt_min (sub_pos.mpr hy) (sub_pos.mpr hz))
  have he : ∀ᶠ n in atTop,
      (smooth u n z-smooth u n x)*(y-x)=
        (smooth u n y-smooth u n x)*(z-x) := by
    filter_upwards [radius_tendsto.eventually (gt_mem_nhds hε)] with n hn
    obtain ⟨a,b,hab⟩ := smooth_affine hu hw n
    have hnx : x<T-(mollifier n).rOut := by
      have H : ε≤T-x := min_le_left _ _
      linarith
    have hny : y<T-(mollifier n).rOut := by
      have H : ε≤T-y := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hnz : z<T-(mollifier n).rOut := by
      have H : ε≤T-z := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    rw [hab x hnx,hab y hny,hab z hnz]
    ring
  have hl := ((smooth_tendsto hu z).sub (smooth_tendsto hu x)).mul_const (y-x)
  have hr := ((smooth_tendsto hu y).sub (smooth_tendsto hu x)).mul_const (z-x)
  exact tendsto_nhds_unique hl (hr.congr' (by filter_upwards [he] with n hn using hn.symm))

/-- A continuous function with zero local weak second derivative is actually
affine throughout the half-line. No global or local classical derivatives of
u are required. -/
theorem affine_of_weak_zero {u : ℝ → ℝ} {T : ℝ}
    (hu : Continuous u) (hw : WeakSecondOn u (fun _ => 0) T) :
    ∃ a b : ℝ, ∀x<T, u x=a*x+b := by
  let a := u (T-1)-u (T-2)
  let b := u (T-2)-a*(T-2)
  refine ⟨a,b,?_⟩
  intro x hx
  have H := three_point hu hw (x := T-2) (y := T-1) (z := x)
    (by linarith) (by linarith) hx
  dsimp [a,b]
  nlinarith

end PDELibNextR21.WeakODEAffine
