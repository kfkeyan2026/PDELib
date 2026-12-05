import PDELib.External.DifferentialGeometry.Analysis.Integration.Convolution.Approximation
import PDELib.External.DifferentialGeometry.Analysis.Integration.Convolution.Laplacian
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Actual compact smooth approximation of planar C² tests

Original private PDELib R22 proofs, 2026; implementation: smooth_tests_r22.
The approximants below are actual convolutions with normalized smooth bumps.
Their support control and uniform convergence, including convergence of the
actual Cartesian Laplacian, are proved from the pinned Mathlib and accepted
DifferentialGeometry integration infrastructure. Original dependency authors
are acknowledged and their notices retained. Personal research use only;
no publication or external transmission.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open PDELib.External.DifferentialGeometry.Analysis
open scoped Topology ContDiff Convolution Pointwise
namespace PDELibNextR22.SmoothWeakApproximation

/-- A concrete normalized smoothing kernel of radius `1/(n+1)`. -/
def mollifier (n : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨(1/((n:ℝ)+1))/2, 1/((n:ℝ)+1), by positivity,
    half_lt_self (by positivity)⟩

def smooth (φ : ℂ → ℝ) (n : ℕ) : ℂ → ℝ :=
  (mollifier n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] φ

theorem radius_tendsto : Tendsto (fun n => (mollifier n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem smooth_contDiff {φ : ℂ → ℝ} (hφ : Continuous φ) (n : ℕ) :
    ContDiff ℝ ∞ (smooth φ n) :=
  (mollifier n).hasCompactSupport_normed.contDiff_convolution_left _
    (mollifier n).contDiff_normed hφ.locallyIntegrable

theorem smooth_compact {φ : ℂ → ℝ} (hc : HasCompactSupport φ) (n : ℕ) :
    HasCompactSupport (smooth φ n) :=
  HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    (mollifier n).hasCompactSupport_normed hc

/-- The actual Laplacian commutes with smoothing of a compact C² test. -/
theorem laplacian_smooth {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (n : ℕ) :
    Laplacian.laplacian (smooth φ n) = smooth (Laplacian.laplacian φ) n := by
  funext x
  exact MeasureTheory.laplacian_convolution_right _
    (mollifier n).continuous_normed.locallyIntegrable hc hφ x

theorem smooth_uniform {φ : ℂ → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    TendstoUniformly (smooth φ) φ atTop :=
  ContDiffBump.tendstoUniformly_normed_convolution radius_tendsto
    (hc.uniformContinuous_of_continuous hφ)

theorem laplacian_smooth_uniform {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    TendstoUniformly (fun n => Laplacian.laplacian (smooth φ n))
      (Laplacian.laplacian φ) atTop := by
  have hd : Continuous (Laplacian.laplacian φ) :=
    continuous_iff_continuousAt.mpr (fun _ => hφ.contDiffAt.continuousAt_laplacian)
  have hdc : HasCompactSupport (Laplacian.laplacian φ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset φ)
  simpa only [laplacian_smooth hφ hc] using smooth_uniform hd hdc

/-- Minkowski support control with the actual kernel radius. -/
theorem smooth_support {φ : ℂ → ℝ} (n : ℕ) :
    tsupport (smooth φ n) ⊆ cthickening (mollifier n).rOut (tsupport φ) := by
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ :=
    MeasureTheory.support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx
  have hyr : dist y 0 ≤ (mollifier n).rOut := by
    have H := subset_tsupport ((mollifier n).normed volume) hy
    rw [(mollifier n).tsupport_normed_eq] at H
    exact H
  apply mem_cthickening_of_dist_le (y+z) z _ _ (subset_tsupport φ hz)
  simpa only [dist_add_self_left, dist_zero_right] using hyr

/-- Every compact test inside an arbitrary open set has a fixed compact
neighborhood inside that set containing all sufficiently fine mollifications. -/
theorem eventually_support {φ : ℂ → ℝ} {Ω : Set ℂ}
    (hc : HasCompactSupport φ) (ho : IsOpen Ω) (hs : tsupport φ ⊆ Ω) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ Ω ∧ tsupport φ ⊆ K ∧
      ∀ᶠ n in atTop, tsupport (smooth φ n) ⊆ K := by
  obtain ⟨ε,hε,hεΩ⟩ := hc.exists_cthickening_subset_open ho hs
  refine ⟨cthickening ε (tsupport φ),hc.cthickening,hεΩ,
    self_subset_cthickening _,?_⟩
  filter_upwards [radius_tendsto.eventually (gt_mem_nhds hε)] with n hn
  exact (smooth_support n).trans (cthickening_mono hn.le _)

/-- Pairing convergence against coefficients continuous only on a fixed
compact set. Values outside the compact set need not even be measurable. -/
theorem pairing_tendsto {f : ℂ → ℝ} {fseq : ℕ → ℂ → ℝ}
    {g : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K)
    (hg : ContinuousOn g K) (hf : Continuous f)
    (hfn : ∀ n, Continuous (fseq n))
    (hs : tsupport f ⊆ K) (hsn : ∀ᶠ n in atTop, tsupport (fseq n) ⊆ K)
    (ht : TendstoUniformly fseq f atTop) :
    Tendsto (fun n => ∫ x : ℂ, g x*fseq n x) atTop
      (𝓝 (∫ x : ℂ, g x*f x)) := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hb : ∀ᶠ n in atTop, ∀ x∈K, ‖fseq n x‖ ≤ C+1 := by
    filter_upwards [Metric.tendstoUniformly_iff.mp ht 1 zero_lt_one] with n hn
    intro x hx
    have H : ‖fseq n x-f x‖ < 1 := by
      simpa only [dist_eq_norm, norm_sub_rev] using hn x
    calc
      ‖fseq n x‖ = ‖(fseq n x-f x)+f x‖ := by congr 1; ring
      _ ≤ ‖fseq n x-f x‖+‖f x‖ := norm_add_le _ _
      _ ≤ C+1 := by linarith [hC x hx]
  have hl : Tendsto (fun n => ∫ x in K, g x*fseq n x) atTop
      (𝓝 (∫ x in K, g x*f x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖*(C+1))
    · exact Eventually.of_forall fun n =>
        (hg.mul (hfn n).continuousOn).aestronglyMeasurable hK.measurableSet
    · filter_upwards [hb] with n hn
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      simpa only [norm_mul] using mul_le_mul_of_nonneg_left (hn x hx) (norm_nonneg (g x))
    · exact (hg.norm.mul continuousOn_const).integrableOn_compact hK
    · exact Eventually.of_forall fun x => tendsto_const_nhds.mul (ht.tendsto_at x)
  have heq {q : ℂ → ℝ} (hq : tsupport q ⊆ K) :
      (∫ x in K, g x*q x) = ∫ x, g x*q x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hq h)),mul_zero]
  rw [heq hs] at hl
  exact hl.congr' (hsn.mono fun n hn => heq hn)

end PDELibNextR22.SmoothWeakApproximation
