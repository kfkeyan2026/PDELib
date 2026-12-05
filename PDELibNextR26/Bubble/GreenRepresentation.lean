import PDELibNextR25.Bubble.PlanarGreenRobin
import PDELibNextR23.Bubble.HarmonicCenterC2
import PDELibNextR26.Bubble.DomainBoundaryCorrection
import PDELib.Elliptic.DiskPoisson
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Genuine interior-source Green integration

Original private PDELib R26 proofs by OpenAI Codex /runtime_restore_r26.
We integrate the actual Perron harmonic family in the closed-domain Banach
space. A compact source strictly inside the domain removes all boundary-centre
singularities of that family. Integrability is proved before commuting the
actual boundary projection and evaluation with the Bochner integral.
The fundamental potential identity uses Mathlib's Haar convolution change of
variables and the inherited DifferentialGeometry local log integrability.
No Green symmetry or assumed source representation is used. Retain original
Mathlib, DifferentialGeometry and PDELib credits; personal research use only.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Convolution
namespace PDELibNextR26.GreenRepresentation
open PDELibNextR7.MovingProjection
open PDELibNextR8 HarmonicLift HarmonicCenter
open PDELibNextR9.HarmonicCenterC1
open PDELibNextR23.HarmonicCenterC2
open PDELibNextR24.HarmonicSpatialDerivative
open PDELibNextR25.PlanarGreenRobin
open PDELib.External.DifferentialGeometry.Analysis

/-- The normalized, actual harmonic regular part as a closed-domain field. -/
def regularField (D : Domain) (ξ : ℂ) : C(closure D.region,ℝ) :=
  (-(8*Real.pi)⁻¹) • regularFunction D ξ

theorem regularField_apply {D : Domain} {ξ : ℂ} (hξ : ξ∈D.region)
    (z : closure D.region) : regularField D ξ z=regularPart D ξ z := by
  obtain ⟨d,hd,hsep⟩ := exists_separated_of_mem hξ
  change -(8*Real.pi)⁻¹*regularFunction D ξ z=_
  rw [regularFunction_apply hd hsep]
  unfold regularPart
  ring

theorem regularField_continuousOn (D : Domain) :
    ContinuousOn (regularField D) D.region := by
  unfold regularField
  exact (regularFunction_contDiffOn_two D).continuousOn.const_smul (-(8*Real.pi)⁻¹ : ℝ)

/-- Source-weighted harmonic fields, including a harmless total definition
outside the source support. -/
def weightedRegular (D : Domain) (f : ℂ → ℝ) (ξ : ℂ) : C(closure D.region,ℝ) :=
  f ξ • regularField D ξ

theorem weightedRegular_continuous {D : Domain} {f : ℂ → ℝ}
    (hf : Continuous f) (hs : tsupport f⊆D.region) :
    Continuous (weightedRegular D f) := by
  apply (hf.continuousOn.smul (regularField_continuousOn D)).continuous_of_tsupport_subset
    D.isOpen
  exact (tsupport_smul_subset_left f (regularField D)).trans hs

theorem weightedRegular_compact (D : Domain) {f : ℂ → ℝ}
    (hc : HasCompactSupport f) : HasCompactSupport (weightedRegular D f) :=
  hc.smul_right

theorem weightedRegular_integrable {D : Domain} {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (hs : tsupport f⊆D.region) :
    Integrable (weightedRegular D f) :=
  (weightedRegular_continuous hf hs).integrable_of_hasCompactSupport
    (weightedRegular_compact D hc)

theorem weightedRegular_apply {D : Domain} {f : ℂ → ℝ}
    (hs : tsupport f⊆D.region) (ξ : ℂ) (z : closure D.region) :
    weightedRegular D f ξ z=f ξ*regularPart D ξ z := by
  by_cases hξ : ξ∈tsupport f
  · change f ξ*regularField D ξ z=_
    rw [regularField_apply (hs hξ)]
  · simp [weightedRegular,image_eq_zero_of_notMem_tsupport hξ]

/-- Integrating this harmonic family is a real Banach integral. -/
def regularIntegral (D : Domain) (f : ℂ → ℝ) : C(closure D.region,ℝ) :=
  ∫ ξ, weightedRegular D f ξ

theorem regular_source_integrable {D : Domain} {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (hs : tsupport f⊆D.region)
    (z : closure D.region) : Integrable (fun ξ => regularPart D ξ z*f ξ) := by
  have h := (ContinuousMap.evalCLM ℝ z).integrable_comp (weightedRegular_integrable hc hf hs)
  simpa only [ContinuousMap.evalCLM_apply,weightedRegular_apply hs,mul_comm] using h

theorem regularIntegral_apply {D : Domain} {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (hs : tsupport f⊆D.region)
    (z : closure D.region) :
    regularIntegral D f z=∫ ξ, regularPart D ξ z*f ξ := by
  rw [regularIntegral,ContinuousMap.integral_apply (weightedRegular_integrable hc hf hs)]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [weightedRegular_apply hs,mul_comm]

theorem regularFunction_projection (D : Domain) (ξ : ℂ) :
    operator D (boundaryTrace D (regularFunction D ξ))=regularFunction D ξ := by
  classical
  unfold regularFunction
  split_ifs with h
  · change operator D (boundaryTrace D (extend D _))=operator D _
    congr 1
    ext z
    exact extend_trace D _ z
  · simp only [map_zero]

theorem regularField_projection (D : Domain) (ξ : ℂ) :
    operator D (boundaryTrace D (regularField D ξ))=regularField D ξ := by
  simp only [regularField,map_smul,regularFunction_projection]

theorem weightedRegular_projection (D : Domain) (f : ℂ → ℝ) (ξ : ℂ) :
    operator D (boundaryTrace D (weightedRegular D f ξ))=weightedRegular D f ξ := by
  simp only [weightedRegular,map_smul,regularField_projection]

/-- The actual Perron projection commutes with this proved-integrable family. -/
theorem regularIntegral_projection {D : Domain} {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (hs : tsupport f⊆D.region) :
    operator D (boundaryTrace D (regularIntegral D f))=regularIntegral D f := by
  have H := ((operator D).comp (boundaryTrace D)).integral_comp_comm
    (weightedRegular_integrable hc hf hs)
  change (∫ ξ, operator D (boundaryTrace D (weightedRegular D f ξ)))=
    operator D (boundaryTrace D (regularIntegral D f)) at H
  rw [← H]
  simp only [weightedRegular_projection,regularIntegral]

/-- The physical logarithmic pole times a compact continuous source is integrable. -/
theorem fundamental_source_integrable {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (z : ℂ) :
    Integrable (fun ξ => fundamental ξ z*f ξ) := by
  have H := (hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
    locallyIntegrable_log_norm_complex hf z).integrable_swap
  have H' : Integrable (fun ξ => Real.log ‖z-ξ‖*f ξ) := H
  convert H'.const_mul (-(2*Real.pi)⁻¹) using 1
  funext ξ
  unfold fundamental
  ring

/-- Source-variable integral identity for the actual normalized convolution. -/
theorem potential_eq_integral (f : ℂ → ℝ) (z : ℂ) :
    PDELib.Elliptic.DiskPoisson.potential f z=∫ ξ, fundamental ξ z*f ξ := by
  unfold PDELib.Elliptic.DiskPoisson.potential
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [convolution_mul_swap,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold fundamental
  ring

end PDELibNextR26.GreenRepresentation
