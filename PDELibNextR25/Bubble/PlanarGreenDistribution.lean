import PDELibNextR25.Bubble.PlanarGreenRobin
import PDELib.External.DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.Distribution
import PDELib.External.DifferentialGeometry.Analysis.Integration.Integral.Laplacian

/-!
# Actual normalized point-source identity for the general planar Green field

Original private PDELib R25 assembly by OpenAI Codex /weak_identification_r25.
The translated logarithmic test proof follows the already accepted private
`DiskGreenDistribution.log_test`; that private declaration is not imported or
bypassed. Instead its short translation argument is reproved using the public,
attributed DifferentialGeometry logarithmic distribution theorem and Haar
translation invariance. The harmonic term is the actual Perron solution.
The final integral is an actual Bochner integral against planar volume; its
integrability is proved alongside the point-source equality. No symmetry,
Fubini theorem, or integral representation for general Poisson sources is claimed.
Retain inherited PDELib, DifferentialGeometry and Mathlib author attribution
and personal research-use scope.
-/
noncomputable section
open MeasureTheory Metric Set InnerProductSpace
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR25.PlanarGreenRobin
open PDELibNextR7.MovingProjection

/-- Translation of the public logarithmic fundamental-solution identity to
an arbitrary physical pole, including actual test-product integrability. -/
theorem translated_log_test (ξ : ℂ) {φ : ℂ → ℝ} (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ 2 φ) :
    Integrable (fun z => Real.log ‖z-ξ‖ * Laplacian.laplacian φ z) ∧
      ∫ z, Real.log ‖z-ξ‖ * Laplacian.laplacian φ z = 2*Real.pi*φ ξ := by
  let e := fun z : ℂ => Real.log ‖z-ξ‖ * Laplacian.laplacian φ z
  let ψ := fun z : ℂ => φ (ξ-z)
  have hd : ContDiff ℝ 2 ψ := hφ.comp (contDiff_const.sub contDiff_id)
  have hs : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subLeft ξ)
  have he (z : ℂ) : e (ξ-z) = Real.log ‖z‖ * Laplacian.laplacian ψ z := by
    simp only [e,ψ,laplacian_comp_const_sub,show ξ-z-ξ = -z by abel,norm_neg]
  constructor
  · change Integrable e
    apply ((volume.measurePreserving_sub_left ξ).integrable_comp_emb
      (Homeomorph.subLeft ξ).toMeasurableEquiv.measurableEmbedding (g := e)).mp
    simpa only [Function.comp_def,he] using integrable_log_norm_mul_laplacian hs hd
  · change ∫ z, e z = _
    rw [←integral_sub_left_eq_self e volume ξ]
    simp_rw [he]
    simpa [ψ] using integral_log_norm_mul_laplacian hs hd

/-- The constructed regular part contributes no distributional source in
the actual domain. Compact support is required inside that same domain. -/
theorem regularPart_test {D : Domain} {ξ : ℂ} (hξ : ξ∈D.region) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ⊆D.region) :
    Integrable (fun z => regularPart D ξ z * Laplacian.laplacian φ z) ∧
      ∫ z, regularPart D ξ z * Laplacian.laplacian φ z = 0 := by
  have hh (z : ℂ) (hz : z∈tsupport φ) := (regularPart_harmonic hξ).1 z (hs hz)
  constructor
  · apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
    · have hcont : ContinuousOn (regularPart D ξ) (tsupport φ) :=
        fun z hz => (hh z hz).1.continuousAt.continuousWithinAt
      exact (hcont.mul (continuous_laplacian_complex hφ).continuousOn).integrableOn_compact hc
    · intro z hz
      apply tsupport_laplacian_subset φ
      apply subset_tsupport
      intro he
      exact hz (by change regularPart D ξ z * Laplacian.laplacian φ z = 0; rw [he,mul_zero])
  · have hp := integral_smul_laplacian_eq_integral_laplacian_smul (μ := volume) hφ hc
      (fun z hz => (hh z hz).1)
    have hz (z : ℂ) : φ z * Laplacian.laplacian (regularPart D ξ) z = 0 := by
      by_cases ht : z∈tsupport φ
      · simp [(hh z ht).2.self_of_nhds]
      · simp [image_eq_zero_of_notMem_tsupport ht]
    calc
      _ = ∫ z, Laplacian.laplacian φ z • regularPart D ξ z := by
        apply integral_congr_ae
        filter_upwards with z
        exact mul_comm _ _
      _ = ∫ z, φ z • Laplacian.laplacian (regularPart D ξ) z := hp.symm
      _ = 0 := by simp only [smul_eq_mul,hz,integral_zero]

/-- The general-domain field has exactly one unit point source for `-Δ`,
with no unproved integrability hidden in the totalized integral. -/
theorem kernel_test {D : Domain} {ξ : ℂ} (hξ : ξ∈D.region) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ⊆D.region) :
    Integrable (fun z => kernel D ξ z * (-Laplacian.laplacian φ z)) ∧
      ∫ z, kernel D ξ z * (-Laplacian.laplacian φ z) = φ ξ := by
  obtain ⟨hiLog,hLog⟩ := translated_log_test ξ hc hφ
  obtain ⟨hiH,hH⟩ := regularPart_test hξ hφ hc hs
  have he (z : ℂ) : kernel D ξ z * (-Laplacian.laplacian φ z) =
      (Real.log ‖z-ξ‖ * Laplacian.laplacian φ z)/(2*Real.pi)+
        regularPart D ξ z * Laplacian.laplacian φ z := by
    unfold kernel fundamental
    ring
  simp_rw [he]
  constructor
  · exact (hiLog.div_const (2*Real.pi)).add hiH
  · rw [integral_add (hiLog.div_const (2*Real.pi)) hiH,integral_div,hLog,hH,add_zero]
    field_simp

/-- The normalized fundamental test pairing on the original physical domain. -/
theorem integral_kernel_neg_laplacian {D : Domain} {ξ : ℂ} (hξ : ξ∈D.region)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ⊆D.region) :
    ∫ z, kernel D ξ z * (-Laplacian.laplacian φ z) = φ ξ :=
  (kernel_test hξ hφ hc hs).2

end PDELibNextR25.PlanarGreenRobin
