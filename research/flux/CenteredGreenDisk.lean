module

/-
Private PDELib research supplement. Locally written for Proposition 2.8 of
the author's planar Lane–Emden manuscript. We thank qinz1yang and the
DifferentialGeometry contributors for the annular divergence, polar normal
and Green identities imported via PDELib, and the Mathlib contributors for
Bochner integration and Fréchet calculus. The existing PDELib provenance
records identify the green modules at 7a48598d35109aa99d1cc678e2724c213cdf4ff3
and their earlier Laplacian dependencies at fd2f07fba4c6c102ba626c59153ad98da8f0d442.
The new arguments below remove the inner boundary for regular fields, transport
the identity to a physical ball, and insert the actual two Poisson equations.
-/

public import PDELib.External.DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.Distribution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

open Set Metric Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology
open PDELib.External.DifferentialGeometry.Analysis

namespace PlanarLE.LocalDisk

def circlePoint (a : ℂ) (r θ : ℝ) : ℂ := a + Complex.polarCoord.symm (r, θ)

def normal (θ : ℝ) : ℂ := Complex.polarCoord.symm (1, θ)

/-- Flux against the outward normal, including the arc-length factor. -/
def normalFlux (a : ℂ) (F G : ℂ → ℝ) (r θ : ℝ) : ℝ :=
  r * (F (circlePoint a r θ) * Real.cos θ + G (circlePoint a r θ) * Real.sin θ)

/-- Ordered scalar Green flux. Swapping the two profiles reverses its sign. -/
def crossFlux (a : ℂ) (v u : ℂ → ℝ) (r θ : ℝ) : ℝ :=
  let z := circlePoint a r θ
  r * (v z * fderiv ℝ u z (normal θ) - u z * fderiv ℝ v z (normal θ))

theorem circlePoint_mem_closedBall {a : ℂ} {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (θ : ℝ) : circlePoint a r θ ∈ closedBall a R := by
  simpa only [circlePoint, mem_closedBall, dist_eq_norm, add_sub_cancel_left,
    Complex.norm_polarCoord_symm, abs_of_nonneg hr] using hrR

/-- The inner boundary has vanishing total flux for every locally continuous
field on the closed disk. The proof bounds the two components uniformly. -/
theorem tendsto_normalFlux_zero {a : ℂ} {R : ℝ} {F G : ℂ → ℝ} (hR : 0 < R)
    (hF : ContinuousOn F (closedBall a R)) (hG : ContinuousOn G (closedBall a R)) :
    Tendsto (fun r : ℝ => ∫ θ in -Real.pi..Real.pi, normalFlux a F G r θ)
      (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousOn (fun z => |F z| + |G z|) (closedBall a R) :=
    hF.abs.add hG.abs
  obtain ⟨C, hC⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn hcont
  have hbound (z : ℂ) (hz : z ∈ closedBall a R) : |F z| + |G z| ≤ C :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC z hz)
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left inf_le_left
  have hlim : Tendsto (fun r : ℝ => (r * C) * |Real.pi - (-Real.pi)|)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using (hid.mul_const C).mul_const |Real.pi - (-Real.pi)|
  apply squeeze_zero_norm' _ hlim
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hR).filter_mono inf_le_left]
    with r hr hrR
  have hrpos : 0 < r := hr
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro θ _
  let z := circlePoint a r θ
  have hcos : |F z * Real.cos θ| ≤ |F z| := by
    rw [abs_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg (F z))
  have hsin : |G z * Real.sin θ| ≤ |G z| := by
    rw [abs_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg (G z))
  change ‖r * (F z * Real.cos θ + G z * Real.sin θ)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hrpos]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    ((add_le_add hcos hsin).trans (hbound z (circlePoint_mem_closedBall hrpos.le hrR.le θ))))
    hrpos.le

private theorem integral_divergence_zero_center {R : ℝ} {F G : ℂ → ℝ} (hR : 0 < R)
    (hF : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ 1 F z)
    (hG : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ 1 G z) :
    (∫ z in closedBall 0 R, complexDivergence F G z) =
      ∫ θ in -Real.pi..Real.pi, normalFlux 0 F G R θ := by
  have hset : {z : ℂ | ‖z‖ ≤ R} = closedBall 0 R :=
    Set.ext fun _ => mem_closedBall_zero_iff.symm
  have hd : ContinuousOn (complexDivergence F G) (closedBall 0 R) := by
    intro z hz
    exact ((((hF z hz).continuousAt_fderiv (by norm_num)).clm_apply
      (continuousAt_const (y := (1 : ℂ)))).add
      (((hG z hz).continuousAt_fderiv (by norm_num)).clm_apply
        (continuousAt_const (y := Complex.I)))).continuousWithinAt
  have hi : IntegrableOn (complexDivergence F G) {z : ℂ | ‖z‖ ≤ R} := by
    rw [hset]
    exact hd.integrableOn_compact (isCompact_closedBall 0 R)
  have harea := (tendsto_integral_annulus_zero hi).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  rw [hset] at harea
  have hinner := tendsto_normalFlux_zero hR
    (fun z hz => (hF z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hG z hz).continuousAt.continuousWithinAt)
  let I := ∫ θ in -Real.pi..Real.pi, normalFlux 0 F G R θ
  have hflux : Tendsto
      (fun r : ℝ => I - ∫ θ in -Real.pi..Real.pi, normalFlux 0 F G r θ)
      (𝓝[>] 0) (𝓝 I) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := I)).sub hinner
  apply tendsto_nhds_unique harea (hflux.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hR).filter_mono inf_le_left]
    with r hr hrR
  have hg := integral_complexDivergence_annulus (F := F) (G := G) hr hrR.le
    (fun z hz => hF z (mem_closedBall_zero_iff.mpr hz.2))
    (fun z hz => hG z (mem_closedBall_zero_iff.mpr hz.2))
  simpa only [I, normalFlux, circlePoint, zero_add] using hg.symm

/-- Translation of the *restricted* area integral. -/
theorem integral_closedBall_translate (a : ℂ) (R : ℝ) (f : ℂ → ℝ) :
    (∫ z in closedBall a R, f z) = ∫ z in closedBall 0 R, f (a + z) := by
  classical
  have hm (z : ℂ) : a + z ∈ closedBall a R ↔ z ∈ closedBall 0 R := by
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero]
  let g := (closedBall a R).indicator f
  have he (z : ℂ) : g (a + z) = (closedBall (0 : ℂ) R).indicator (fun w => f (a + w)) z := by
    by_cases hz : z ∈ closedBall 0 R
    · simp only [g, indicator_of_mem ((hm z).mpr hz), indicator_of_mem hz]
    · simp only [g, indicator_of_notMem (fun h => hz ((hm z).mp h)), indicator_of_notMem hz]
  calc
    _ = ∫ z : ℂ, g z := (integral_indicator isClosed_closedBall.measurableSet).symm
    _ = ∫ z : ℂ, g (a + z) := (integral_add_left_eq_self (μ := volume) g a).symm
    _ = _ := by simp_rw [he]; exact integral_indicator isClosed_closedBall.measurableSet

/-- Planar Gauss identity on the actual closed ball, with only local C¹
regularity of each field component at its points. -/
theorem integral_divergence_closedBall {a : ℂ} {R : ℝ} {F G : ℂ → ℝ} (hR : 0 < R)
    (hF : ∀ z ∈ closedBall a R, ContDiffAt ℝ 1 F z)
    (hG : ∀ z ∈ closedBall a R, ContDiffAt ℝ 1 G z) :
    (∫ z in closedBall a R, complexDivergence F G z) =
      ∫ θ in -Real.pi..Real.pi, normalFlux a F G R θ := by
  have hm (z : ℂ) (hz : z ∈ closedBall 0 R) : a + z ∈ closedBall a R := by
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using hz
  have ht : ContDiff ℝ 1 (fun z : ℂ => a + z) := contDiff_const.add contDiff_id
  have h := integral_divergence_zero_center (F := fun z => F (a + z))
    (G := fun z => G (a + z)) hR
    (fun z hz => (hF _ (hm z hz)).comp z ht.contDiffAt)
    (fun z hz => (hG _ (hm z hz)).comp z ht.contDiffAt)
  rw [integral_closedBall_translate]
  simpa only [complexDivergence, fderiv_comp_add_left, normalFlux, circlePoint, zero_add] using h

/-- The local cross-Green identity on a fixed nonzero-radius physical ball. -/
theorem integral_cross_green {a : ℂ} {R : ℝ} {v u : ℂ → ℝ} (hR : 0 < R)
    (hv : ∀ z ∈ closedBall a R, ContDiffAt ℝ 2 v z)
    (hu : ∀ z ∈ closedBall a R, ContDiffAt ℝ 2 u z) :
    (∫ z in closedBall a R,
      v z * Laplacian.laplacian u z - u z * Laplacian.laplacian v z) =
      ∫ θ in -Real.pi..Real.pi, crossFlux a v u R θ := by
  let field (e : ℂ) (z : ℂ) := v z * fderiv ℝ u z e - u z * fderiv ℝ v z e
  have hreg (e : ℂ) (z : ℂ) (hz : z ∈ closedBall a R) : ContDiffAt ℝ 1 (field e) z :=
    ((hv z hz |>.of_le (by norm_num)).mul
      (((hu z hz).fderiv_right (by norm_num)).clm_apply contDiffAt_const)).sub
      ((hu z hz |>.of_le (by norm_num)).mul
        (((hv z hz).fderiv_right (by norm_num)).clm_apply contDiffAt_const))
  have he (θ : ℝ) : normalFlux a (field 1) (field Complex.I) R θ = crossFlux a v u R θ := by
    simp only [normalFlux, crossFlux, field, normal, apply_polar_unit]
    ring
  calc
    _ = ∫ z in closedBall a R, complexDivergence (field 1) (field Complex.I) z := by
      apply setIntegral_congr_fun isClosed_closedBall.measurableSet
      intro z hz
      exact (complexDivergence_green (hv z hz) (hu z hz)).symm
    _ = _ := by
      simpa only [he] using integral_divergence_closedBall hR (hreg 1) (hreg Complex.I)

/-- Finite-exponent energy imbalance for classical positive Lane–Emden
solutions. The sign corresponds to v ∂νu − u ∂νv. -/
theorem integral_LE_energy_difference {a : ℂ} {R p q : ℝ} {u v : ℂ → ℝ}
    (hR : 0 < R) (hu : ∀ z ∈ closedBall a R, ContDiffAt ℝ 2 u z)
    (hv : ∀ z ∈ closedBall a R, ContDiffAt ℝ 2 v z)
    (hu_pos : ∀ z ∈ closedBall a R, 0 < u z) (hv_pos : ∀ z ∈ closedBall a R, 0 < v z)
    (hu_eq : ∀ z ∈ closedBall a R, -(Laplacian.laplacian u z) = v z ^ p)
    (hv_eq : ∀ z ∈ closedBall a R, -(Laplacian.laplacian v z) = u z ^ q) :
    (∫ z in closedBall a R, u z ^ (q + 1) - v z ^ (p + 1)) =
      ∫ θ in -Real.pi..Real.pi, crossFlux a v u R θ := by
  rw [← integral_cross_green hR hv hu]
  apply setIntegral_congr_fun isClosed_closedBall.measurableSet
  intro z hz
  have eu : Laplacian.laplacian u z = -(v z ^ p) := by linarith [hu_eq z hz]
  have ev : Laplacian.laplacian v z = -(u z ^ q) := by linarith [hv_eq z hz]
  change u z ^ (q + 1) - v z ^ (p + 1) = v z * Laplacian.laplacian u z - u z * Laplacian.laplacian v z
  rw [eu, ev, Real.rpow_add (hu_pos z hz), Real.rpow_add (hv_pos z hz),
    Real.rpow_one, Real.rpow_one]
  ring

end PlanarLE.LocalDisk
