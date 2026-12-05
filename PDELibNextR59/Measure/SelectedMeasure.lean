import PDELibNextR59.Measure.DiskMass
import PDELibNextR58.Bubble.DiskSelected
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Mass concentration of the original selected Dirichlet solution

Original private research code by OpenAI Codex. The field and calibration come
from PDELib R58. The test-integral characterization of weak convergence of
finite measures is from Mathlib (Kalle Kytölä and contributors).
-/
noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped BoundedContinuousFunction ENNReal NNReal
namespace PDELibNextR59.SelectedMeasure
open PDELibNextR58.DiskProjection (domain)
open PDELibNextR58.DiskSelected
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR46.SelectedFamily (HasFamily)

variable {M δ₀ : ℝ} {s : Parameter domain → State domain}

def source (M δ₀ : ℝ) (s : Parameter domain → State domain) (δ : ℝ) (z : ℂ) : ℝ :=
  PDELibBubble.Disk.load (δ^2) * Real.exp (branchField M δ₀ s δ z)

theorem source_eq_density (hc : HasDiskCalibration M δ₀ s) {δ : ℝ}
    (hδ : 0 < δ) (hs : δ < PDELibNextR58.DiskState.threshold M δ₀) {z : ℂ}
    (hz : z ∈ domain.region) : source M δ₀ s δ z = DiskMass.density δ z := by
  rw [source, branchField_eq_projected hc hδ hs (subset_closure hz),
    PDELibNextR58.DiskProjection.source_eq (sq_pos_of_pos hδ) (subset_closure hz)]
  simp [DiskMass.density, PDELibNextR7.MovingProjection.sqDist]

/-- Exact physical mass on every concentric subdisk at every valid scale. -/
theorem mass_on_ball (hc : HasDiskCalibration M δ₀ s) {δ R : ℝ}
    (hδ : 0 < δ) (hs : δ < PDELibNextR58.DiskState.threshold M δ₀)
    (hR : 0 < R) (hR1 : R ≤ 1) :
    (∫ z in ball (0 : ℂ) R, source M δ₀ s δ z) = 8 * Real.pi * R^2 / (δ^2 + R^2) := by
  rw [← DiskMass.area_mass hδ hR]
  apply setIntegral_congr_fun measurableSet_ball
  exact fun z hz => source_eq_density hc hδ hs (ball_subset_ball hR1 hz)

theorem source_integrable (hc : HasDiskCalibration M δ₀ s) {δ : ℝ}
    (hδ : 0 < δ) (hs : δ < PDELibNextR58.DiskState.threshold M δ₀) :
    IntegrableOn (source M δ₀ s δ) domain.region := by
  apply (DiskMass.density_integrableOn hδ 1).congr
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℂ)) measurableSet_ball] with z hz
  exact (source_eq_density hc hδ hs hz).symm

/-- The measure of the actual PDE source on its physical domain. Outside the
valid positive scale interval it is extended by zero. -/
def physicalMeasure (hc : HasDiskCalibration M δ₀ s) (δ : ℝ) : FiniteMeasure ℂ :=
  if h : 0 < δ ∧ δ < PDELibNextR58.DiskState.threshold M δ₀ then
    ⟨(volume.restrict domain.region).withDensity
      (fun z => ENNReal.ofReal (source M δ₀ s δ z)),
      isFiniteMeasure_withDensity_ofReal (source_integrable hc h.1 h.2).2⟩
  else 0

private theorem physical_valid (hc : HasDiskCalibration M δ₀ s) {δ : ℝ}
    (h : 0 < δ ∧ δ < PDELibNextR58.DiskState.threshold M δ₀) :
    physicalMeasure hc δ = ⟨(volume.restrict domain.region).withDensity
      (fun z => ENNReal.ofReal (source M δ₀ s δ z)),
      isFiniteMeasure_withDensity_ofReal (source_integrable hc h.1 h.2).2⟩ := by
  exact dite_eq_left h

/-- The limiting measure on the whole plane. -/
def atom : FiniteMeasure ℂ :=
  ⟨ENNReal.ofReal (8 * Real.pi) • Measure.dirac (0 : ℂ),
    ⟨by simp; finiteness⟩⟩

theorem test_physical (hc : HasDiskCalibration M δ₀ s) (f : ℂ →ᵇ ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hs : δ < PDELibNextR58.DiskState.threshold M δ₀) :
    (∫ z, f z ∂(physicalMeasure hc δ : Measure ℂ)) =
      ∫ z in domain.region, DiskMass.density δ z * f z := by
  have hvalid : 0 < δ ∧ δ < PDELibNextR58.DiskState.threshold M δ₀ := ⟨hδ, hs⟩
  rw [physical_valid hc hvalid]
  change (∫ z, f z ∂(volume.restrict domain.region).withDensity _) = _
  have hm : AEMeasurable (fun z => ENNReal.ofReal (source M δ₀ s δ z))
      (volume.restrict domain.region) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (source_integrable hc hδ hs).aestronglyMeasurable.aemeasurable
  calc
    _ = ∫ z in domain.region, (ENNReal.ofReal (source M δ₀ s δ z)).toReal • f z :=
      integral_withDensity_eq_integral_toReal_smul₀ hm
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_ball
      intro z hz
      change (ENNReal.ofReal (source M δ₀ s δ z)).toReal * f z = _
      rw [source_eq_density hc hδ hs hz, ENNReal.toReal_ofReal
        (by unfold DiskMass.density; positivity)]

theorem test_atom (f : ℂ →ᵇ ℝ) :
    (∫ z, f z ∂(atom : Measure ℂ)) = 8 * Real.pi * f 0 := by
  change (∫ z, f z ∂(ENNReal.ofReal (8 * Real.pi)) • Measure.dirac (0 : ℂ)) = _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- Weak convergence in Mathlib's topology on finite measures, for the selected
R58 solutions and original load. -/
theorem tendsto_physical (hc : HasDiskCalibration M δ₀ s) :
    Tendsto (physicalMeasure hc) (𝓝[>] 0) (𝓝 atom) := by
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro f
  rw [test_atom]
  apply (DiskMass.test_limit f).congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hc.1).filter_mono nhdsWithin_le_nhds] with δ hδ hs
  exact (test_physical hc f hδ hs).symm

/-- The source measures of the family obtained from the solved nonlinear
equation converge without input of any mass or compactness condition. -/
theorem exists_concentrating_family {M : ℝ} (hM : 0 < M) :
    ∃ (K δ₀ : ℝ) (s : Parameter domain → State domain) (hc : HasDiskCalibration M δ₀ s),
      0 < K ∧ 0 < δ₀ ∧ HasFamily domain (1/2) M K δ₀ s ∧
      Tendsto (physicalMeasure hc) (𝓝[>] 0) (𝓝 atom) := by
  obtain ⟨_, K, δ₀, _, _, _, _, hK, hδ₀, _, _, _, s, hf, _, _, _, _, _, hc⟩ :=
    PDELibNextR58.DiskSelected.exists_same_family_disk_branch hM
  exact ⟨K, δ₀, s, hc, hK, hδ₀, hf, tendsto_physical hc⟩

end PDELibNextR59.SelectedMeasure
