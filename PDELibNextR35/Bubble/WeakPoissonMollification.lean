import PDELibNextR25.Bubble.WeakHarmonicMollifier

/-!
# Actual local smoothing of continuous weak Poisson and Jacobi equations

Original private PDELib R35 proofs by OpenAI Codex (contributor weak_laplacian_r35).
The genuine normalized convolution is tested in the original compact C² weak
equation. Its actual Laplacian equals the convolution of F-uV, and both state
and Laplacian converge uniformly on compact interior sets. Neither classical
regularity of u nor any convergence or PDE transport statement is assumed.
Mathlib, DifferentialGeometry and inherited PDELib authorship is retained.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open PDELib.External.DifferentialGeometry.Analysis
open scoped Topology ContDiff Convolution
namespace PDELibNextR35.WeakPoissonMollification
open PDELibNextR22.SmoothWeakApproximation
open PDELibNextR22.SmoothWeakEquation
open PDELibNextR25.WeakHarmonicMollifier (shifted_kernel_support)

/-- Genuine mollification converges locally uniformly for every continuous
ambient field, without a compact-support or global uniform-continuity input. -/
theorem smooth_locallyUniform {u : ℂ → ℝ} (hu : Continuous u) :
    TendstoLocallyUniformly (smooth u) u atTop := by
  apply MeasureTheory.tendstoLocallyUniformly_convolution_right
    (Eventually.of_forall fun n => (mollifier n).nonneg_normed)
    (Eventually.of_forall fun n => (mollifier n).integral_normed)
    (ContDiffBump.tendsto_support_normed_smallSets radius_tendsto) hu

theorem smooth_uniformOn {u : ℂ → ℝ} (hu : Continuous u)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (smooth u) u atTop K :=
  tendstoLocallyUniformly_iff_forall_isCompact.mp (smooth_locallyUniform hu) K hK

/-- Exact area pairing with the translated actual normalized kernel. -/
theorem smooth_eq_pairing (u : ℂ → ℝ) (n : ℕ) (x : ℂ) :
    smooth u n x = ∫ y,u y*(mollifier n).normed volume (x-y) := by
  rw [smooth,← convolution_flip]
  simp only [convolution_def,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply,smul_eq_mul,mul_comm]

/-- The lower-order term is moved through actual integrable compact pairings,
giving the genuine weak Laplacian with source F-uV. -/
theorem poisson_pairing {Ω : Set ℂ} {u V F : ℂ → ℝ}
    (hu : Continuous u) (hV : Continuous V) (hF : Continuous F)
    (hw : C2WeakOn Ω u V F) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    (∫ x,u x*Laplacian.laplacian φ x)=∫ x,(F x-u x*V x)*φ x := by
  have h := hw φ hφ hc hs
  rw [adjoint_pairing_eq isOpen_univ hu.continuousOn hV.continuousOn
    hφ hc (subset_univ _)] at h
  have iF : Integrable (fun x => F x*φ x) :=
    (hF.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have iV : Integrable (fun x => (u x*V x)*φ x) :=
    ((hu.mul hV).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  simp only [sub_mul]
  rw [integral_sub iF iV]
  linarith

/-- On each admissible kernel ball, the Laplacian of the actual smoothed weak
state is the actual smoothing of F-uV. No derivative of the original state is
required. -/
theorem laplacian_smooth_eq {Ω : Set ℂ} {u V F : ℂ → ℝ}
    (hu : Continuous u) (hV : Continuous V) (hF : Continuous F)
    (hw : C2WeakOn Ω u V F) (n : ℕ) {x : ℂ}
    (hball : closedBall x (mollifier n).rOut ⊆ Ω) :
    Laplacian.laplacian (smooth u n) x=smooth (fun y => F y-u y*V y) n x := by
  have htinf : ContDiff ℝ ∞ (fun y : ℂ => (mollifier n).normed volume (x-y)) :=
    (mollifier n).contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have ht : ContDiff ℝ 2 (fun y : ℂ => (mollifier n).normed volume (x-y)) :=
    htinf.of_le (by simp)
  have hc : HasCompactSupport (fun y : ℂ => (mollifier n).normed volume (x-y)) :=
    (mollifier n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
  have H := poisson_pairing hu hV hF hw ht hc ((shifted_kernel_support n x).trans hball)
  simp only [laplacian_comp_const_sub] at H
  rw [smooth_eq_pairing]
  rw [smooth,laplacian_convolution_left _ (mollifier n).hasCompactSupport_normed
    (mollifier n).contDiff_normed hu.locallyIntegrable,← convolution_flip]
  simpa only [convolution_def,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply,smul_eq_mul,mul_comm] using H

/-- Every fixed compact interior set eventually admits all translated kernels.
The resulting exact Laplacian identity is uniform over that compact set. -/
theorem eventually_laplacian_eq {Ω K : Set ℂ} {u V F : ℂ → ℝ}
    (ho : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hu : Continuous u) (hV : Continuous V) (hF : Continuous F)
    (hw : C2WeakOn Ω u V F) :
    ∀ᶠ n in atTop, ∀x∈K,Laplacian.laplacian (smooth u n) x=
      smooth (fun y => F y-u y*V y) n x := by
  obtain ⟨ε,hε,hεΩ⟩ := hK.exists_cthickening_subset_open ho hKΩ
  filter_upwards [radius_tendsto.eventually (gt_mem_nhds hε)] with n hn
  intro x hx
  apply laplacian_smooth_eq hu hV hF hw n
  intro y hy
  apply hεΩ
  exact mem_cthickening_of_dist_le y x ε K hx ((mem_closedBall.mp hy).trans hn.le)

/-- The actual smoothed Laplacian converges uniformly on every compact
interior set to the continuous physical source F-uV. -/
theorem laplacian_smooth_uniformOn {Ω K : Set ℂ} {u V F : ℂ → ℝ}
    (ho : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hu : Continuous u) (hV : Continuous V) (hF : Continuous F)
    (hw : C2WeakOn Ω u V F) :
    TendstoUniformlyOn (fun n => Laplacian.laplacian (smooth u n))
      (fun y => F y-u y*V y) atTop K := by
  apply (smooth_uniformOn (hF.sub (hu.mul hV)) hK).congr
  filter_upwards [eventually_laplacian_eq ho hK hKΩ hu hV hF hw] with n hn
  exact fun x hx => (hn x hx).symm

end PDELibNextR35.WeakPoissonMollification
