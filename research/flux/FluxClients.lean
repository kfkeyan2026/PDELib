import CenteredGreenDisk
import PlanarPowerStress
import PDELibNextR15.Bubble.CenterIntegral

/-!
# A two-component classical client of the local flux formulas

Independent of any assumptions about concentration, the two smooth fields below
solve the coupled system with real exponents p = q = 1. They are unequal and
strictly positive on a disk about the origin. The cross-Green flux there has a
strictly positive lower bound, detecting reversal of its sign.

Original private research code by OpenAI Codex. Thanks to the mathlib contributors
for Fréchet calculus, real trigonometric functions and exponentials, and to
qinz1yang and the DifferentialGeometry contributors for the Cartesian
Laplacian interface reused via PDELib. The area evaluation is the R15
PDELib theorem for Lebesgue measure on the complex plane.
-/

noncomputable section

open Filter Metric MeasureTheory InnerProductSpace
open scoped Topology
open PDELib.External.DifferentialGeometry.Analysis
open PlanarLE.LocalDisk
open PlanarLE.Prop28.PowerStress

namespace PlanarLE.Prop28.FluxClient

/-- Cartesian Laplacian of a one-dimensional profile along a real linear functional. -/
private theorem ridge_laplacian (L : ℂ →L[ℝ] ℝ) (f g k : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (k t) t) (z : ℂ) :
    Laplacian.laplacian (fun w => f (L w)) z =
      k (L z) * ((L 1)^2 + (L Complex.I)^2) := by
  have hD : fderiv ℝ (fun w => f (L w)) = fun w => g (L w) • L :=
    funext fun w => ((hf (L w)).comp_hasFDerivAt w L.hasFDerivAt).fderiv
  have hJ := ((hg (L z)).comp_hasFDerivAt z L.hasFDerivAt).smul_const L
  change HasFDerivAt (fun w => g (L w) • L) ((k (L z) • L).smulRight L) z at hJ
  rw [laplacian_complex_eq_fderiv, hD, hJ.fderiv]
  simp [smul_eq_mul]
  ring

def oscillatory (z : ℂ) : ℝ := Real.cos z.re
def exponential (z : ℂ) : ℝ := (1/4 : ℝ) * Real.exp z.im
def u : ℂ → ℝ := oscillatory + exponential
def v : ℂ → ℝ := oscillatory - exponential

private theorem smooth_oscillatory : ContDiff ℝ 2 oscillatory := by
  exact Complex.reCLM.contDiff.cos

private theorem smooth_exponential : ContDiff ℝ 2 exponential := by
  exact contDiff_const.mul Complex.imCLM.contDiff.exp

private theorem smooth_u : ContDiff ℝ 2 u := smooth_oscillatory.add smooth_exponential
private theorem smooth_v : ContDiff ℝ 2 v := smooth_oscillatory.sub smooth_exponential

private theorem laplacian_oscillatory (z : ℂ) :
    Laplacian.laplacian oscillatory z = -oscillatory z := by
  have h := ridge_laplacian Complex.reCLM Real.cos (fun t => -Real.sin t)
    (fun t => -Real.cos t) Real.hasDerivAt_cos (fun t => (Real.hasDerivAt_sin t).neg) z
  unfold oscillatory
  simpa using h

private theorem laplacian_exponential (z : ℂ) :
    Laplacian.laplacian exponential z = exponential z := by
  let g : ℝ → ℝ := fun t => (1/4 : ℝ) * Real.exp t
  have hg (t : ℝ) : HasDerivAt g (g t) t := (Real.hasDerivAt_exp t).const_mul (1/4)
  unfold exponential
  simpa [g] using ridge_laplacian Complex.imCLM g g g hg hg z

/-- Both PDEs hold pointwise throughout the plane. -/
theorem equations (z : ℂ) :
    -Laplacian.laplacian u z = v z ^ (1 : ℝ) ∧
      -Laplacian.laplacian v z = u z ^ (1 : ℝ) := by
  constructor
  · rw [u, smooth_oscillatory.contDiffAt.laplacian_add smooth_exponential.contDiffAt,
      laplacian_oscillatory, laplacian_exponential, Real.rpow_one]
    change -(-oscillatory z + exponential z) = oscillatory z - exponential z
    ring
  · rw [v, smooth_oscillatory.contDiffAt.laplacian_sub smooth_exponential.contDiffAt,
      laplacian_oscillatory, laplacian_exponential, Real.rpow_one]
    change -(-oscillatory z - exponential z) = oscillatory z + exponential z
    ring

theorem values_at_origin : u 0 = 5/4 ∧ v 0 = 3/4 := by
  norm_num [u, v, oscillatory, exponential]

theorem strict_separation (z : ℂ) : v z < u z := by
  change oscillatory z - (1/4 : ℝ) * Real.exp z.im <
    oscillatory z + (1/4 : ℝ) * Real.exp z.im
  linarith [Real.exp_pos z.im]

/-- A concrete, non-identical pair satisfies both translation laws and the
dilation law centred at an arbitrary point. -/
theorem stress_laws (a z : ℂ) :
    (complexDivergence (xx 1 1 u v) (xy u v) z = 0 ∧
        complexDivergence (xy u v) (yy 1 1 u v) z = 0) ∧
      complexDivergence (dilationX a 1 1 u v) (dilationY a 1 1 u v) z =
        2 * potential 1 1 u v z := by
  obtain ⟨hu, hv⟩ := equations z
  exact ⟨translation_divergence smooth_u.contDiffAt smooth_v.contDiffAt
      (by norm_num) (by norm_num) hu hv,
    dilation_divergence a smooth_u.contDiffAt smooth_v.contDiffAt
      (by norm_num) (by norm_num) hu hv⟩

/-- There is a positive-radius disk where both components are positive and
the actual outward cross flux is bounded below by half the area. -/
theorem exists_disk_positive_flux :
    ∃ R : ℝ, 0 < R ∧ (∀ z ∈ closedBall (0 : ℂ) R, 0 < v z ∧ v z < u z) ∧
      Real.pi * R ^ 2 / 2 ≤ ∫ θ in -Real.pi..Real.pi, crossFlux 0 v u R θ := by
  let e : ℂ → ℝ := fun z => u z ^ (2 : ℕ) - v z ^ (2 : ℕ)
  have ec : Continuous e := (smooth_u.continuous.pow 2).sub (smooth_v.continuous.pow 2)
  have ev : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < v z :=
    (tendsto_order.1 (smooth_v.continuous.tendsto 0)).1 0 (by rw [values_at_origin.2]; norm_num)
  have ee : ∀ᶠ z in 𝓝 (0 : ℂ), (1/2 : ℝ) < e z := by
    apply (tendsto_order.1 (ec.tendsto 0)).1
    norm_num [e, values_at_origin.1, values_at_origin.2]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ev.and ee)
  let R := r / 2
  have hR : 0 < R := half_pos hr
  have hh (z : ℂ) (hz : z ∈ closedBall 0 R) : 0 < v z ∧ (1/2 : ℝ) < e z :=
    hball (closedBall_subset_ball (show R < r from half_lt_self hr) hz)
  have harea := PDELibNextR15.CenterIntegral.volume_closedBall_real (0 : ℂ) hR.le
  have const_eq : (∫ _ : ℂ in closedBall 0 R, (1/2 : ℝ)) = Real.pi * R^2 / 2 := by
    rw [setIntegral_const, harea, smul_eq_mul]
    ring
  have hmono : (∫ _ : ℂ in closedBall 0 R, (1/2 : ℝ)) ≤ ∫ z in closedBall 0 R, e z :=
    setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) R)) (ec.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) R)) isClosed_closedBall.measurableSet
      (fun z hz => (hh z hz).2.le)
  have hflux := integral_LE_energy_difference (a := 0) (p := 1) (q := 1) hR
    (fun _ _ => smooth_u.contDiffAt) (fun _ _ => smooth_v.contDiffAt)
    (fun z hz => (hh z hz).1.trans (strict_separation z)) (fun z hz => (hh z hz).1)
    (fun z _ => (equations z).1) (fun z _ => (equations z).2)
  have hflux' : (∫ z in closedBall 0 R, e z) =
      ∫ θ in -Real.pi..Real.pi, crossFlux 0 v u R θ := by
    simpa only [e, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] using hflux
  exact ⟨R, hR, fun z hz => ⟨(hh z hz).1, strict_separation z⟩,
    const_eq.symm.le.trans (hmono.trans hflux'.le)⟩

end PlanarLE.Prop28.FluxClient
