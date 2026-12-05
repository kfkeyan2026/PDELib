import PDELibNextR28.Bubble.EnergyPoisson
import PDELibNextR28.Bubble.BubblePotentialParameters

/-!
# The physical moving-bubble Jacobi local energy estimate

Original private PDELib R28 proofs by OpenAI Codex /energy_bridge_r28.
The coefficient is the genuine planar Liouville bubble potential and is
proved equal to the actual R28 continuous-field potential on the original
domain. The local estimate is derived from the PDE and the proved coefficient
bound, with actual Fréchet derivatives and integrability proved by cutoffs.
The factor 16/δ² is explicit. This is not a scale-uniform inverse estimate or
an H₀¹ trace theorem. Mathlib, inherited PDELib and DifferentialGeometry
attributions remain in force. Personal research use only; no publication.
-/
noncomputable section
open Set MeasureTheory InnerProductSpace
open PDELib.External.DifferentialGeometry.Analysis
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
set_option maxHeartbeats 1000000
namespace PDELibNextR28.EnergyJacobi
open PDELibNextR7.MovingProjection
open EnergyLocal

/-- The actual moving Liouville Jacobi coefficient on the physical plane. -/
def coefficient (δ : ℝ) (ξ z : ℂ) : ℝ := 8*δ^2/(δ^2+‖z-ξ‖^2)^2

theorem coefficient_nonneg (δ : ℝ) (ξ z : ℂ) : 0 ≤ coefficient δ ξ z := by
  unfold coefficient
  positivity

theorem coefficient_continuous {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    Continuous (coefficient δ ξ) := by
  unfold coefficient
  exact continuous_const.div
    ((continuous_const.add ((continuous_id.sub continuous_const).norm.pow 2)).pow 2)
    (fun z => by change (δ^2+‖z-ξ‖^2)^2 ≠ 0; positivity)

/-- Equality with the actual closure-field potential used by the R26/R28
Jacobi operator; this identifies the analytic estimate with that operator. -/
theorem coefficient_eq_field (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (z : closure D.region) :
    coefficient δ ξ z = BubblePotentialParameters.potential D (δ,ξ) z :=
  by simpa only [coefficient] using (BubblePotentialParameters.potential_apply D (p := (δ,ξ)) hδ z).symm

theorem coefficient_le (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {z : ℂ} (hz : z ∈ D.region) : coefficient δ ξ z ≤ 8/δ^2 := by
  have H := ((BubblePotentialParameters.potential D (δ,ξ)).norm_coe_le_norm
    ⟨z,subset_closure hz⟩).trans (BubblePotentialParameters.potential_norm_le D (p := (δ,ξ)) hδ)
  rw [← coefficient_eq_field D hδ ξ, Real.norm_eq_abs,
    abs_of_nonneg (coefficient_nonneg δ ξ z)] at H
  exact H

/-- True moving-centre Jacobi Caccioppoli with explicit scale dependence.
No energy inequality, right inverse, or derivative bound is an input. -/
theorem homogeneous_caccioppoli (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {u η : ℂ → ℝ} (hu : ContDiffOn ℝ 2 u D.region)
    (heq : ∀x∈D.region, -Laplacian.laplacian u x = coefficient δ ξ x * u x)
    (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ D.region) :
    Integrable (fun x => (η x)^2 * energyDensity u x) ∧
      (∫x in D.region, (η x)^2 * energyDensity u x) ≤
        (16/δ^2) * (∫x in D.region, (η x)^2 * (u x)^2) +
          4 * (∫x in D.region, (u x)^2 * energyDensity η x) := by
  have hv := coefficient_continuous hδ ξ
  have hA := caccioppoli D.isOpen hu (hv.continuousOn.mul hu.continuousOn) heq hη hc hs
  simp only [Pi.mul_apply] at hA
  have hmass : Integrable (fun x => (η x)^2 * (u x)^2) := by
    have H := integrable_cutoff D.isOpen (hη.continuous.mul hη.continuous)
      hc.mul_right (tsupport_mul_subset_left.trans hs) (hu.continuousOn.pow 2)
    convert H using 1
    ext x
    simp only [Pi.mul_apply, Pi.pow_apply, pow_two]
  have hsrc : Integrable (fun x => |coefficient δ ξ x * u x * u x| * (η x)^2) := by
    have H := integrable_cutoff D.isOpen (hη.continuous.mul hη.continuous)
      hc.mul_right (tsupport_mul_subset_left.trans hs)
      ((hv.continuousOn.mul hu.continuousOn).mul hu.continuousOn).abs
    convert H using 1
    ext x
    simp only [Pi.mul_apply, pow_two]
    ring
  have hbound : (∫x in D.region, |coefficient δ ξ x * u x * u x| * (η x)^2) ≤
      (8/δ^2) * (∫x in D.region, (η x)^2 * (u x)^2) := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on hsrc.integrableOn (hmass.const_mul (8/δ^2)).integrableOn
      D.isOpen.measurableSet
    intro x hx
    have he : coefficient δ ξ x * u x * u x = coefficient δ ξ x * (u x)^2 := by ring
    rw [he, abs_of_nonneg (mul_nonneg (coefficient_nonneg δ ξ x) (sq_nonneg _))]
    calc
      _ = coefficient δ ξ x * ((η x)^2 * (u x)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (coefficient_le D hδ ξ hx)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨energy_integrable D.isOpen hu hη hc hs,?_⟩
  calc
    _ ≤ 2 * ((8/δ^2) * (∫x in D.region, (η x)^2 * (u x)^2)) +
        4 * (∫x in D.region, (u x)^2 * energyDensity η x) := by linarith
    _ = _ := by ring

/-- The same physical estimate after displaying the natural δ² energy
weight. The cutoff derivative term retains its actual geometric scale. -/
theorem scaled_energy_bound (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {u η : ℂ → ℝ} (hu : ContDiffOn ℝ 2 u D.region)
    (heq : ∀x∈D.region, -Laplacian.laplacian u x = coefficient δ ξ x * u x)
    (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ D.region) :
    δ^2 * (∫x in D.region, (η x)^2 * energyDensity u x) ≤
      16 * (∫x in D.region, (η x)^2 * (u x)^2) +
        4*δ^2 * (∫x in D.region, (u x)^2 * energyDensity η x) := by
  have H := mul_le_mul_of_nonneg_left
    (homogeneous_caccioppoli D hδ ξ hu heq hη hc hs).2 (sq_nonneg δ)
  convert H using 1
  field_simp

/-- Nonvacuous physical acceptance client: the actual resonant Dirichlet
mode has positive local energy and satisfies the explicit scale-one bound. -/
theorem resonant_physical_client :
    let η : ℂ → ℝ := EnergyPoisson.ResonantClient.cutoff
    let u : ℂ → ℝ := PDELibNextR27.ResonantDisk.mode
    let Ω := PDELibNextR27.ResonantDisk.domain.region
    0 < (∫x in Ω, (η x)^2 * energyDensity u x) ∧
      (∫x in Ω, (η x)^2 * energyDensity u x) ≤
        16 * (∫x in Ω, (η x)^2 * (u x)^2) +
          4 * (∫x in Ω, (u x)^2 * energyDensity η x) := by
  dsimp only
  refine ⟨EnergyPoisson.ResonantClient.mode_local_energy_pos,?_⟩
  have H := homogeneous_caccioppoli PDELibNextR27.ResonantDisk.domain
    (δ := 1) (by norm_num) 0 PDELibNextR27.ResonantDisk.mode_smooth.contDiffOn
    (fun x _ => by
      simpa only [coefficient, PDELibNextR27.ResonantDisk.potential,
        one_pow, mul_one, sub_zero] using PDELibNextR27.ResonantDisk.mode_equation x)
    (EnergyPoisson.ResonantClient.cutoff.contDiff : ContDiff ℝ 1
      (EnergyPoisson.ResonantClient.cutoff : ℂ → ℝ))
    EnergyPoisson.ResonantClient.cutoff.hasCompactSupport
    EnergyPoisson.ResonantClient.cutoff_support
  simpa only [one_pow, div_one] using H.2

end PDELibNextR28.EnergyJacobi
