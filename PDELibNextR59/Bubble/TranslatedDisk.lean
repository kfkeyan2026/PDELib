import PDELibNextR58.Bubble.DiskSelected
import PDELibNextR59.Measure.DiskMass
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Dirichlet Gelfand bubbles on disks of arbitrary centre and radius

Original private research code by OpenAI Codex. We reuse the PDELib R7 physical
Laplacian computation, the R58 selected unit-disk projection and the R59 polar
mass calculation. The change of variables uses Mathlib's Haar measure results.
The point of concentration is the geometric centre of the chosen disk.
-/
noncomputable section
open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped BoundedContinuousFunction
namespace PDELibNextR59.TranslatedDisk
open PDELibNextR7.MovingProjection (core sqDist)
open PDELibNextR58.DiskProjection (domain)

def field (c : ℂ) (R δ : ℝ) (z : ℂ) : ℝ :=
  2 * Real.log (R^2 + δ^2) + core (δ^2) c z

def load (R δ : ℝ) : ℝ := 8 * δ^2 / (R^2 + δ^2)^2

def source (c : ℂ) (R δ : ℝ) (z : ℂ) : ℝ := load R δ * Real.exp (field c R δ z)

theorem field_eq (c : ℂ) (R δ : ℝ) (z : ℂ) :
    field c R δ z = 2 * Real.log (R^2 + δ^2) - 2 * Real.log (δ^2 + ‖z-c‖^2) := by
  unfold field core sqDist
  ring

theorem boundary (c : ℂ) {R : ℝ} (hR : 0 < R) (δ : ℝ) {z : ℂ}
    (hz : z ∈ frontier (ball c R)) : field c R δ z = 0 := by
  rw [frontier_ball _ hR.ne', mem_sphere, dist_eq_norm] at hz
  rw [field_eq, hz, add_comm (R^2), sub_self]

theorem positive {c z : ℂ} {R δ : ℝ} (hδ : 0 < δ) (hz : z ∈ ball c R) :
    0 < field c R δ z := by
  rw [mem_ball, dist_eq_norm] at hz
  have hs := (sq_lt_sq₀ (norm_nonneg (z-c)) ((norm_nonneg _).trans hz.le)).2 hz
  have hlog := Real.log_lt_log (by positivity : 0 < δ^2 + ‖z-c‖^2)
    (by linarith : δ^2 + ‖z-c‖^2 < R^2 + δ^2)
  rw [field_eq]
  linarith

theorem regular (c : ℂ) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    ContDiffAt ℝ 2 (field c R δ) z :=
  contDiffAt_const.add (PDELibNextR7.MovingProjection.core_smooth (sq_pos_of_pos hδ) c z)

theorem source_eq (c : ℂ) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    source c R δ z = DiskMass.density δ (z-c) := by
  have hA : 0 < R^2 + δ^2 := by positivity
  have hB : 0 < δ^2 + ‖z-c‖^2 := by positivity
  rw [source, field_eq, Real.exp_sub, two_mul, Real.exp_add, Real.exp_log hA,
    two_mul, Real.exp_add, Real.exp_log hB]
  unfold load DiskMass.density
  field_simp

/-- Classical original nonlinear equation, including the disk centre. -/
theorem equation (c : ℂ) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    -Laplacian.laplacian (field c R δ) z = load R δ * Real.exp (field c R δ z) := by
  change -Laplacian.laplacian ((fun _ : ℂ => 2 * Real.log (R^2 + δ^2)) + core (δ^2) c) z =
    source c R δ z
  rw [source_eq c R hδ, (contDiffAt_const (c := 2 * Real.log (R^2 + δ^2))).laplacian_add
    (PDELibNextR7.MovingProjection.core_smooth (sq_pos_of_pos hδ) c z), laplacian_const]
  simpa [DiskMass.density,sqDist] using
    PDELibNextR7.MovingProjection.core_laplacian (sq_pos_of_pos hδ) c z

theorem load_rescale {R : ℝ} (hR : 0 < R) (δ : ℝ) :
    load R δ = PDELibBubble.Disk.load ((δ/R)^2) / R^2 := by
  unfold load PDELibBubble.Disk.load
  have h : R^2 + δ^2 ≠ 0 := by positivity
  field_simp

/-- Pullback of exactly the R58 projection on the corresponding unit disk. -/
theorem eq_projection {c z : ℂ} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hz : z ∈ closedBall c R) :
    field c R δ z = PDELibNextR7.MovingProjection.projected domain ((δ/R)^2) 0
      (R⁻¹ • (z-c)) := by
  have hn : ‖R⁻¹ • (z-c)‖ = ‖z-c‖ / R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
    ring
  have hz' : R⁻¹ • (z-c) ∈ closure domain.region := by
    change R⁻¹ • (z-c) ∈ closure (ball (0 : ℂ) 1)
    rw [closure_ball _ one_ne_zero, mem_closedBall, dist_zero_right, hn]
    exact (div_le_one hR).2 (by simpa [mem_closedBall,dist_eq_norm] using hz)
  rw [field_eq, PDELibNextR58.DiskConcentration.projected_formula _ hz', hn]
  have h₁ : 1 + (δ/R)^2 = (R^2 + δ^2)/R^2 := by field_simp
  have h₂ : (δ/R)^2 + (‖z-c‖/R)^2 = (δ^2 + ‖z-c‖^2)/R^2 := by ring
  have h₃ : R^2 ≠ 0 := by positivity
  rw [h₁,h₂,Real.log_div (by positivity) h₃,Real.log_div (by positivity) h₃]
  ring

/-- On the calibrated range the transported profile is exactly the selected
nonlinear R58 field, including its zero boundary values. -/
theorem eq_selected {M δ₀ : ℝ}
    {s : PDELibNextR45.PhysicalEquation.Parameter domain → PDELibNextR45.NonlinearBlock.State domain}
    (hc : PDELibNextR58.DiskSelected.HasDiskCalibration M δ₀ s) {c z : ℂ} {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hs : δ/R < PDELibNextR58.DiskState.threshold M δ₀)
    (hz : z ∈ closedBall c R) :
    field c R δ z = PDELibNextR58.DiskSelected.branchField M δ₀ s (δ/R) (R⁻¹ • (z-c)) := by
  rw [eq_projection hR hδ hz, PDELibNextR58.DiskSelected.branchField_eq_projected hc (div_pos hδ hR) hs]
  rw [PDELibNextR58.DiskProjection.domain_closure, mem_closedBall, dist_zero_right,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul, div_le_one hR]
  simpa [mem_closedBall, dist_eq_norm] using hz

private theorem shrinks {R : ℝ} (hR : 0 < R) :
    Tendsto (fun δ : ℝ => δ/R) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).div_const R).mono_left nhdsWithin_le_nhds,
    by filter_upwards [self_mem_nhdsWithin] with δ hδ using div_pos hδ hR⟩

theorem centre_blowup (c : ℂ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun δ : ℝ => field c R δ c) (𝓝[>] 0) atTop := by
  apply (PDELibNextR58.DiskConcentration.centre_tends_atTop.comp (shrinks hR)).congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  simpa only [Function.comp_apply, sub_self, smul_zero] using
    (eq_projection (c := c) hR hδ (mem_closedBall_self hR.le)).symm

theorem load_vanish {R : ℝ} (hR : 0 < R) :
    Tendsto (load R) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (load R) 0 := by
    unfold load
    fun_prop (disch := positivity)
  simpa [load] using h.tendsto.mono_left nhdsWithin_le_nhds

private theorem translated_integral (c : ℂ) (r : ℝ) (g : ℂ → ℝ) :
    (∫ z in ball c r, g z) = ∫ z in ball (0 : ℂ) r, g (c+z) := by
  have hset : (fun z : ℂ => c+z) ⁻¹' ball c r = ball 0 r := by
    ext z
    simp [mem_ball, dist_eq_norm]
  simpa only [hset] using ((measurePreserving_add_left (volume : Measure ℂ) c).setIntegral_preimage_emb
    (measurableEmbedding_addLeft c) g (ball c r)).symm

/-- Total physical source inside any concentric subdisk. -/
theorem mass (c : ℂ) (R : ℝ) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    (∫ z in ball c r, source c R δ z) = 8 * Real.pi * r^2 / (δ^2+r^2) := by
  rw [translated_integral, ← DiskMass.area_mass hδ hr]
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  simp [source_eq c R hδ]

private theorem density_scale {R : ℝ} (hR : 0 < R) (δ : ℝ) (z : ℂ) :
    DiskMass.density (δ/R) z = R^2 * DiskMass.density δ (R • z) := by
  rw [DiskMass.density, DiskMass.density, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  by_cases h : δ^2 + (R * ‖z‖)^2 = 0
  · have h₀ : δ = 0 := by nlinarith [sq_nonneg δ, sq_nonneg (R * ‖z‖)]
    simp [h₀]
  · have h₁ : (δ / R)^2 + ‖z‖^2 = (δ^2 + (R * ‖z‖)^2) / R^2 := by field_simp
    rw [h₁]
    field_simp

/-- Change of coordinates for every bounded continuous physical test function.
The square of the domain radius is the area Jacobian. -/
theorem test_rescale (c : ℂ) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (f : ℂ →ᵇ ℝ) :
    (∫ z in ball c R, source c R δ z * f z) =
      ∫ w in ball (0 : ℂ) 1, DiskMass.density (δ/R) w * f (c + R • w) := by
  let g := fun z : ℂ => DiskMass.density δ z * f (c+z)
  have hs := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℂ) g (ball (0 : ℂ) 1) hR
  rw [smul_ball hR.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hR, mul_one,
    Complex.finrank_real_complex, smul_eq_mul] at hs
  rw [translated_integral]
  calc
    _ = ∫ z in ball (0 : ℂ) R, g z := by
      apply setIntegral_congr_fun measurableSet_ball
      intro z _
      simp [source_eq c R hδ,g]
    _ = R^2 * (∫ w in ball (0 : ℂ) 1, g (R • w)) := by rw [hs]; field_simp
    _ = _ := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_ball
      intro w _
      dsimp only
      rw [density_scale hR]
      simp [g,mul_assoc]

/-- The measures of the original nonlinear source tend weakly to the point mass
of weight 8π at the geometric centre, evaluated on all bounded continuous tests. -/
theorem test_limit (c : ℂ) {R : ℝ} (hR : 0 < R) (f : ℂ →ᵇ ℝ) :
    Tendsto (fun δ : ℝ => ∫ z in ball c R, source c R δ z * f z)
      (𝓝[>] 0) (𝓝 (8 * Real.pi * f c)) := by
  let g := f.compContinuous ⟨fun w : ℂ => c + R • w, by fun_prop⟩
  have h := (DiskMass.test_limit g).comp (shrinks hR)
  have hg : g 0 = f c := by
    change f (c + R • 0) = f c
    simp
  rw [hg] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (test_rescale c hR hδ f).symm


theorem source_integrable (c : ℂ) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (source c R δ) (ball c R) := by
  have hf : Continuous (source c R δ) := by
    rw [show source c R δ = fun z => DiskMass.density δ (z-c) from funext (source_eq c R hδ)]
    exact (DiskMass.continuous_density hδ).comp (continuous_id.sub continuous_const)
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall

/-- The actual source relative to Lebesgue area on the chosen disk. At
nonpositive scales the family is extended by the zero measure. -/
def physicalMeasure (c : ℂ) (R δ : ℝ) : FiniteMeasure ℂ :=
  if h : 0 < δ then
    ⟨(volume.restrict (ball c R)).withDensity (fun z => ENNReal.ofReal (source c R δ z)),
      isFiniteMeasure_withDensity_ofReal (source_integrable c R h).2⟩
  else 0

def atom (c : ℂ) : FiniteMeasure ℂ :=
  ⟨ENNReal.ofReal (8 * Real.pi) • Measure.dirac c, ⟨by simp; finiteness⟩⟩

/-- Weak convergence of the physical measures in Mathlib's finite-measure topology. -/
theorem measure_limit (c : ℂ) {R : ℝ} (hR : 0 < R) :
    Tendsto (physicalMeasure c R) (𝓝[>] 0) (𝓝 (atom c)) := by
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro f
  change Tendsto _ _ (𝓝 (∫ x, f x ∂(ENNReal.ofReal (8*Real.pi) • Measure.dirac c)))
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  apply (test_limit c hR f).congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hpos : 0 < δ := hδ
  have hv : physicalMeasure c R δ =
      ⟨(volume.restrict (ball c R)).withDensity (fun z => ENNReal.ofReal (source c R δ z)),
        isFiniteMeasure_withDensity_ofReal (source_integrable c R hpos).2⟩ :=
    dite_eq_left hpos
  rw [hv]
  change _ = ∫ z, f z ∂(volume.restrict (ball c R)).withDensity _
  have hm : AEMeasurable (fun z => ENNReal.ofReal (source c R δ z))
      (volume.restrict (ball c R)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (source_integrable c R hδ).aestronglyMeasurable.aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm (Filter.Eventually.of_forall
    fun _ => ENNReal.ofReal_lt_top) _]
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  change source c R δ z * f z = (ENNReal.ofReal (source c R δ z)).toReal * f z
  rw [ENNReal.toReal_ofReal (by rw [source_eq c R hδ]; unfold DiskMass.density; positivity)]

end PDELibNextR59.TranslatedDisk
