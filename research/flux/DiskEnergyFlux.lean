import CenteredGreenDisk
import PlanarPowerStress
import HarmonicEnergyWeights

/-!
# Local Lane–Emden energy and Pohozaev identities

Written for the private PDELib supplement to Proposition 2.8 of the author's
planar manuscript. We use the local calculus in the imported supplement and
the annulus integration of the DifferentialGeometry contributors via PDELib.
-/

noncomputable section
open Set Metric Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology
open PDELib.External.DifferentialGeometry.Analysis
open PlanarLE.LocalDisk

namespace PlanarLE.Prop28.DiskEnergy

/-- The finite-exponent hypotheses on an interior closed disk. -/
structure ClassicalPair (a : ℂ) (R p q : ℝ) (u v : ℂ → ℝ) : Prop where
  u_reg : ∀ z ∈ closedBall a R, ContDiffAt ℝ 2 u z
  v_reg : ∀ z ∈ closedBall a R, ContDiffAt ℝ 2 v z
  u_pos : ∀ z ∈ closedBall a R, 0 < u z
  v_pos : ∀ z ∈ closedBall a R, 0 < v z
  u_eq : ∀ z ∈ closedBall a R, -(Laplacian.laplacian u z) = v z ^ p
  v_eq : ∀ z ∈ closedBall a R, -(Laplacian.laplacian v z) = u z ^ q

def energy (a : ℂ) (R t : ℝ) (w : ℂ → ℝ) : ℝ :=
  ∫ z in closedBall a R, w z ^ (t + 1)

private theorem energy_integrable {a : ℂ} {R : ℝ} {w : ℂ → ℝ}
    (hw : ∀ z ∈ closedBall a R, ContDiffAt ℝ 2 w z)
    (hpos : ∀ z ∈ closedBall a R, 0 < w z) (t : ℝ) :
    IntegrableOn (fun z => w z ^ (t + 1)) (closedBall a R) := by
  have hc : ContinuousOn (fun z => w z ^ (t + 1)) (closedBall a R) :=
    fun z hz => ((hw z hz).continuousAt.rpow_const (Or.inl (hpos z hz).ne')).continuousWithinAt
  exact hc.integrableOn_compact (isCompact_closedBall a R)

/-- Values and actual outward directional derivatives on the circle. -/
def TraceBound (a : ℂ) (R K : ℝ) (w : ℂ → ℝ) : Prop :=
  ∀ θ : ℝ, |w (circlePoint a R θ)| ≤ K ∧
    |fderiv ℝ w (circlePoint a R θ) (normal θ)| ≤ K

/-- The two energies can differ by at most 4πR K² when the values and
normal derivatives on the boundary have the common bound K. -/
theorem energy_difference_bound {a : ℂ} {R p q K : ℝ} {u v : ℂ → ℝ}
    (hR : 0 < R) (h : ClassicalPair a R p q u v)
    (hu : TraceBound a R K u) (hv : TraceBound a R K v) :
    |energy a R q u - energy a R p v| ≤ (4 * Real.pi * R) * K^2 := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hu 0).1
  have hdiff := integral_LE_energy_difference hR h.u_reg h.v_reg h.u_pos h.v_pos h.u_eq h.v_eq
  rw [integral_sub (energy_integrable h.u_reg h.u_pos q)
    (energy_integrable h.v_reg h.v_pos p)] at hdiff
  change |(∫ z in closedBall a R, u z ^ (q + 1)) -
    (∫ z in closedBall a R, v z ^ (p + 1))| ≤ _
  rw [hdiff]
  have hpoint (θ : ℝ) : ‖crossFlux a v u R θ‖ ≤ R * (K * K + K * K) := by
    let z := circlePoint a R θ
    change ‖R * (v z * fderiv ℝ u z (normal θ) - u z * fderiv ℝ v z (normal θ))‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hR]
    apply mul_le_mul_of_nonneg_left _ hR.le
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add
      (mul_le_mul (hv θ).1 (hu θ).2 (abs_nonneg _) hK)
      (mul_le_mul (hu θ).1 (hv θ).2 (abs_nonneg _) hK)
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -Real.pi) (b := Real.pi) (f := crossFlux a v u R)
    (C := R * (K * K + K * K)) (fun θ _ => hpoint θ)
  rw [Real.norm_eq_abs, abs_of_pos (show 0 < Real.pi - -Real.pi by linarith [Real.pi_pos])] at H
  exact H.trans_eq (by ring)

/-- If both scaled energy integrals have limits on this particular disk, the
PDE and the four boundary estimates identify the two limits. No ratio limit
for the exponents is used. -/
theorem equal_disk_energy_limits {a : ℂ} {R M A B : ℝ}
    {p q P : ℕ → ℝ} {u v : ℕ → ℂ → ℝ} (hR : 0 < R)
    (hP : Tendsto P atTop atTop)
    (hpairs : ∀ᶠ n in atTop, ClassicalPair a R (p n) (q n) (u n) (v n))
    (htrace : ∀ᶠ n in atTop, TraceBound a R (M / P n) (u n) ∧
      TraceBound a R (M / P n) (v n))
    (hA : Tendsto (fun n => P n * energy a R (q n) (u n)) atTop (𝓝 A))
    (hB : Tendsto (fun n => P n * energy a R (p n) (v n)) atTop (𝓝 B)) :
    A = B := by
  have hmajor : Tendsto (fun n => (4 * Real.pi * R * M^2) * (P n)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (tendsto_inv_atTop_zero.comp hP).const_mul (4 * Real.pi * R * M^2)
  have hzero : Tendsto (fun n =>
      P n * energy a R (q n) (u n) - P n * energy a R (p n) (v n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hmajor
    filter_upwards [hP.eventually (eventually_gt_atTop 0), hpairs, htrace] with n hn pair tr
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos hn]
    calc
      _ ≤ P n * ((4 * Real.pi * R) * (M / P n)^2) :=
        mul_le_mul_of_nonneg_left (energy_difference_bound hR pair tr.1 tr.2) hn.le
      _ = _ := by field_simp [hn.ne']
  exact sub_eq_zero.mp (tendsto_nhds_unique (hA.sub hB) hzero)

/-- Translation in both coordinate directions and dilation about the same
physical centre. All three fluxes are derived by integration of the PDE. -/
theorem integrated_pohozaev {a : ℂ} {R p q : ℝ} {u v : ℂ → ℝ}
    (hR : 0 < R) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : ClassicalPair a R p q u v) :
    (∫ θ in -Real.pi..Real.pi,
      normalFlux a (PowerStress.xx p q u v) (PowerStress.xy u v) R θ) = 0 ∧
    (∫ θ in -Real.pi..Real.pi,
      normalFlux a (PowerStress.xy u v) (PowerStress.yy p q u v) R θ) = 0 ∧
    (∫ θ in -Real.pi..Real.pi,
      normalFlux a (PowerStress.dilationX a p q u v) (PowerStress.dilationY a p q u v) R θ) =
      2 * ∫ z in closedBall a R, PowerStress.potential p q u v z := by
  have he z hz := PowerStress.entries_contDiffAt (h.u_reg z hz) (h.v_reg z hz) hp hq
  have hd z hz := PowerStress.dilations_contDiffAt a (h.u_reg z hz) (h.v_reg z hz) hp hq
  have ht z hz := PowerStress.translation_divergence (h.u_reg z hz) (h.v_reg z hz)
    hp hq (h.u_eq z hz) (h.v_eq z hz)
  constructor
  · rw [← integral_divergence_closedBall hR (fun z hz => (he z hz).1)
      (fun z hz => (he z hz).2.1)]
    calc
      _ = ∫ _z in closedBall a R, (0 : ℝ) :=
        setIntegral_congr_fun isClosed_closedBall.measurableSet (fun z hz => (ht z hz).1)
      _ = 0 := by simp
  constructor
  · rw [← integral_divergence_closedBall hR (fun z hz => (he z hz).2.1)
      (fun z hz => (he z hz).2.2)]
    calc
      _ = ∫ _z in closedBall a R, (0 : ℝ) :=
        setIntegral_congr_fun isClosed_closedBall.measurableSet (fun z hz => (ht z hz).2)
      _ = 0 := by simp
  · rw [← integral_divergence_closedBall hR (fun z hz => (hd z hz).1)
      (fun z hz => (hd z hz).2)]
    calc
      _ = ∫ z in closedBall a R, 2 * PowerStress.potential p q u v z :=
        setIntegral_congr_fun isClosed_closedBall.measurableSet (fun z hz =>
          PowerStress.dilation_divergence a (h.u_reg z hz) (h.v_reg z hz)
            hp hq (h.u_eq z hz) (h.v_eq z hz))
      _ = _ := integral_const_mul _ _

/-- Along arbitrary diverging exponents, the scaled physical dilation flux
tends to four times the local energy mass. The two component mass limits
are initially allowed to be different. -/
theorem scaled_dilation_flux_limit {a : ℂ} {R M A B : ℝ}
    {p q : ℕ → ℝ} {u v : ℕ → ℂ → ℝ}
    (hR : 0 < R) (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hpair : ∀ᶠ n in atTop, ClassicalPair a R (p n) (q n) (u n) (v n))
    (htrace : ∀ᶠ n in atTop,
      TraceBound a R (M / EnergyWeight.scale (p n) (q n)) (u n) ∧
      TraceBound a R (M / EnergyWeight.scale (p n) (q n)) (v n))
    (hA : Tendsto (fun n => EnergyWeight.scale (p n) (q n) * energy a R (q n) (u n))
      atTop (𝓝 A))
    (hB : Tendsto (fun n => EnergyWeight.scale (p n) (q n) * energy a R (p n) (v n))
      atTop (𝓝 B)) :
    A = B ∧ Tendsto (fun n => EnergyWeight.scale (p n) (q n)^2 *
      ∫ θ in -Real.pi..Real.pi, normalFlux a
        (PowerStress.dilationX a (p n) (q n) (u n) (v n))
        (PowerStress.dilationY a (p n) (q n) (u n) (v n)) R θ) atTop (𝓝 (4 * A)) := by
  have hAB := equal_disk_energy_limits hR (EnergyWeight.scale_tendsto_atTop hp hq)
    hpair htrace hA hB
  refine ⟨hAB, ?_⟩
  rw [← hAB] at hB
  apply (EnergyWeight.scaled_local_potential_tendsto hp hq hA hB).congr'
  filter_upwards [hp.eventually (eventually_gt_atTop 0), hq.eventually (eventually_gt_atTop 0),
    hpair] with n hpn hqn pair
  rw [(integrated_pohozaev hR hpn.le hqn.le pair).2.2]
  have Iu := (energy_integrable pair.u_reg pair.u_pos (q n)).const_mul ((q n + 1)⁻¹)
  have Iv := (energy_integrable pair.v_reg pair.v_pos (p n)).const_mul ((p n + 1)⁻¹)
  simp only [PowerStress.potential, PowerStress.primitive, integral_add Iu Iv,
    integral_const_mul, energy, div_eq_mul_inv]
  ring

end PlanarLE.Prop28.DiskEnergy
