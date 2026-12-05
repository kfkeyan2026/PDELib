module
public import PDELib.Elliptic.DiskDirichlet
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Bounded pointwise limits of planar harmonic families on a closed disk
The eventual trace need only be circle-integrable. The Herglotz–Riesz integral
gives interior harmonicity; bounded convergence transfers the Poisson identity
to the pointwise limit, without assuming continuity on the limiting circle. -/
@[expose] public noncomputable section
open Set Metric Filter MeasureTheory Complex InnerProductSpace Real
open scoped Topology
namespace PDELib.Elliptic.DomainPerron
local notation "D" => ball (0 : ℂ) 1
local notation "K" => closedBall (0 : ℂ) 1
local notation "S" => sphere (0 : ℂ) 1

/-- The interior Poisson integral is harmonic even for merely integrable data. -/
theorem harmonic_poisson_of_integrable {f : ℂ → ℝ} (h : CircleIntegrable f 0 1) :
    HarmonicOnNhd (fun w => circleAverage (poissonKernel 0 w • f) 0 1) D := by
  have hc : CircleIntegrable (fun w => (f w : ℂ)) 0 1 := by
    simp only [CircleIntegrable,intervalIntegrable_iff] at h ⊢
    exact Complex.ofRealCLM.integrable_comp h
  have ha := analyticOnNhd_circleAverage_herglotzRieszKernel_smul hc
  have outside (z : ℂ) (hz : z ∈ D) : z ∉ sphere (0 : ℂ) |(1 : ℝ)| := by
    simpa [mem_sphere] using (mem_ball.mp hz).ne
  intro x hx
  refine (harmonicAt_congr_nhds (f₂ := fun w => (circleAverage
    (fun ξ => herglotzRieszKernel 0 w ξ • (f ξ : ℂ)) 0 1).re) ?_).2
    (ha x (outside x hx)).harmonicAt_re
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  exact (re_circleAverage_herglotzRieszKernel_smul h (outside z hz)).symm

/-- A uniformly bounded sequence of continuous disk traces has a pointwise
circle-integrable limit; dominated convergence passes the Poisson extension
inside the circle average at each fixed pole. -/
theorem poisson_limit {u : ℕ → ℂ → ℝ} {f : ℂ → ℝ}
    (hc : ∀ n, ContinuousOn (u n) S) {M : ℝ} (hM : ∀ n z, z ∈ S → ‖u n z‖ ≤ M)
    (ht : ∀ z ∈ S, Tendsto (fun n => u n z) atTop (𝓝 (f z))) :
    CircleIntegrable f 0 1 ∧ ∀ w ∈ D,
      Tendsto (fun n => circleAverage (poissonKernel 0 w • u n) 0 1) atTop
        (𝓝 (circleAverage (poissonKernel 0 w • f) 0 1)) := by
  let Z := circleMap (0:ℂ) 1
  have hs (t : ℝ) : Z t ∈ S := circleMap_mem_sphere _ zero_le_one t
  have huc (n : ℕ) : Continuous (fun t : ℝ => u n (Z t)) :=
    (hc n).comp_continuous (continuous_circleMap _ _) hs
  have hlim (t : ℝ) : Tendsto (fun n => u n (Z t)) atTop (𝓝 (f (Z t))) := ht _ (hs _)
  have hm : AEStronglyMeasurable (fun t => f (Z t)) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (huc n).aestronglyMeasurable)
      (Filter.Eventually.of_forall hlim)
  have hb (t : ℝ) : ‖f (Z t)‖ ≤ M :=
    le_of_tendsto (hlim t).norm (Filter.Eventually.of_forall fun n => hM n _ (hs _))
  have hci : IntervalIntegrable (fun _ : ℝ => M) volume 0 (2*π) := intervalIntegrable_const
  refine ⟨intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hci).mono' hm.restrict
    (Filter.Eventually.of_forall hb)),?_⟩
  intro w hw
  have hk : ContinuousOn (poissonKernel 0 w) S := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact Complex.continuous_re.comp_continuousOn (by
      simpa using continuousOn_herglotzRieszKernel_sphere (R := (1:ℝ))
        (c := (0:ℂ)) (w := w) (by simpa [mem_sphere] using (mem_ball.mp hw).ne))
  obtain ⟨C,hC⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn hk
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (hs 0))
  have hkZ : Continuous (fun t => poissonKernel 0 w (Z t)) :=
    hk.comp_continuous (continuous_circleMap _ _) hs
  let F := fun (n : ℕ) (t : ℝ) => poissonKernel 0 w (Z t) * u n (Z t)
  let v := fun t : ℝ => poissonKernel 0 w (Z t) * f (Z t)
  change Tendsto (fun n => (2*π)⁻¹ • ∫ t in (0:ℝ)..2*π, F n t) atTop
    (𝓝 ((2*π)⁻¹ • ∫ t in (0:ℝ)..2*π, v t))
  refine tendsto_const_nhds.smul ?_
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C*M)
  · exact Filter.Eventually.of_forall fun n => (hkZ.mul (huc n)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun t _ =>
      (norm_mul _ _).le.trans (mul_le_mul (hC _ (hs t)) (hM n _ (hs t)) (norm_nonneg _) hC0)
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun t _ => tendsto_const_nhds.mul (hlim t)

/-- No boundary continuity of the limiting function is required for harmonicity
on the open disk. -/
theorem harmonic_disk_of_bounded_pointwise_limit {u : ℕ → ℂ → ℝ} {f : ℂ → ℝ}
    (hu : ∀ n, HarmonicContOnCl (u n) D) {M : ℝ} (hM : ∀ n z, z ∈ S → ‖u n z‖ ≤ M)
    (ht : ∀ z ∈ K, Tendsto (fun n => u n z) atTop (𝓝 (f z))) : HarmonicOnNhd f D := by
  obtain ⟨hg,hP⟩ := poisson_limit (fun n => (hu n).continuousOn_ball.mono sphere_subset_closedBall)
    hM (fun z hz => ht z (sphere_subset_closedBall hz))
  have eqP (z : ℂ) (hz : z ∈ D) : f z = circleAverage (poissonKernel 0 z • f) 0 1 := by
    have heqn : (fun n => circleAverage (poissonKernel 0 z • u n) 0 1) = fun n => u n z :=
      funext fun n => (hu n).circleAverage_poissonKernel_smul hz
    exact tendsto_nhds_unique (ht z (ball_subset_closedBall hz)) (heqn ▸ hP z hz)
  intro z hz
  refine (harmonicAt_congr_nhds (f₂ := fun w => circleAverage (poissonKernel 0 w • f) 0 1) ?_).2
    (harmonic_poisson_of_integrable hg z hz)
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  exact eqP y hy

end PDELib.Elliptic.DomainPerron
