import PDELibNextR22.Bubble.SmoothWeakEquation
import PDELib.Elliptic.MaximumPrinciple

/-!
# Local smoothing and the maximum principle for actual weak harmonic fields

Original private PDELib R25 proofs by OpenAI Codex /weak_identification_r25.
The functions are the actual normalized convolutions of the credited R22
mollifier. Their Laplacian is computed using DifferentialGeometry's actual
convolution differentiation and the original compact-test weak equation.
The genuine classical maximum principle then passes through uniform limits.
No harmonicity, mean-value identity, maximum principle or C² regularity of the
weak candidate is supplied as an extra premise. Preserve inherited Mathlib,
DifferentialGeometry and PDELib author notices. Personal research use only.
-/
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open PDELib.External.DifferentialGeometry.Analysis
open scoped Topology ContDiff Convolution
namespace PDELibNextR25.WeakHarmonicMollifier
open PDELibNextR22.SmoothWeakApproximation
open PDELibNextR22.SmoothWeakEquation

/-- The genuine zero-potential, zero-source compact smooth weak equation. -/
abbrev WeakOn (Ω : Set ℂ) (u : ℂ → ℝ) : Prop :=
  SmoothWeakOn Ω u (fun _ => 0) (fun _ => 0)

/-- The translated actual test kernel has the required physical support. -/
theorem shifted_kernel_support (n : ℕ) (x : ℂ) :
    tsupport (fun y : ℂ => (mollifier n).normed volume (x-y)) ⊆
      closedBall x (mollifier n).rOut := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have H := subset_tsupport ((mollifier n).normed volume) hy
  rw [(mollifier n).tsupport_normed_eq] at H
  simpa only [mem_closedBall,dist_eq_norm,sub_zero,norm_sub_rev] using H

/-- On every admissible kernel ball, the actual smooth convolution has zero
Laplacian by testing the original weak equation against that translated kernel. -/
theorem laplacian_smooth_eq_zero {Ω : Set ℂ} {u : ℂ → ℝ}
    (hu : Continuous u) (hw : WeakOn Ω u) (n : ℕ) {x : ℂ}
    (hball : closedBall x (mollifier n).rOut ⊆ Ω) :
    Laplacian.laplacian (smooth u n) x=0 := by
  have ht : ContDiff ℝ ∞ (fun y : ℂ => (mollifier n).normed volume (x-y)) :=
    (mollifier n).contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hc : HasCompactSupport (fun y : ℂ => (mollifier n).normed volume (x-y)) :=
    (mollifier n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
  have H := hw _ ht hc ((shifted_kernel_support n x).trans hball)
  simp only [PDELibNextR15.WeakRemovableBasic.adjoint,zero_mul,add_zero,
    laplacian_comp_const_sub,integral_zero] at H
  rw [smooth,laplacian_convolution_left _ (mollifier n).hasCompactSupport_normed
    (mollifier n).contDiff_normed hu.locallyIntegrable,
    ← convolution_flip]
  simpa only [convolution_def,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply,smul_eq_mul,mul_comm] using H

/-- Harmonicity of the actual approximants is uniform over every compact subset
of the original open set, and follows from its geometric separation. -/
theorem eventually_laplacian_zero {Ω K : Set ℂ} {u : ℂ → ℝ}
    (ho : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hu : Continuous u) (hw : WeakOn Ω u) :
    ∀ᶠ n in atTop, ∀x∈K,Laplacian.laplacian (smooth u n) x=0 := by
  obtain ⟨ε,hε,hεΩ⟩ := hK.exists_cthickening_subset_open ho hKΩ
  filter_upwards [radius_tendsto.eventually (gt_mem_nhds hε)] with n hn
  intro x hx
  apply laplacian_smooth_eq_zero hu hw n
  intro y hy
  apply hεΩ
  exact mem_cthickening_of_dist_le y x ε K hx ((mem_closedBall.mp hy).trans hn.le)

/-- The actual weak maximum principle on compactly contained sets. The candidate
need only be continuous; no classical derivatives or mean-value premise occur. -/
theorem interior_maximum {Ω s : Set ℂ} {u : ℂ → ℝ} {C : ℝ}
    (ho : IsOpen Ω) (hs : IsCompact (closure s)) (hsΩ : closure s ⊆ Ω)
    (hu : Continuous u) (hc : HasCompactSupport u) (hw : WeakOn Ω u)
    (hb : ∀x∈frontier s,u x≤C) : ∀x∈closure s,u x≤C := by
  intro x hx
  apply le_of_forall_pos_le_add
  intro ε hε
  have hA := Metric.tendstoUniformly_iff.mp (smooth_uniform hu hc) (ε/2) (by positivity)
  obtain ⟨n,hn,hΔ⟩ := (hA.and (eventually_laplacian_zero ho hs hsΩ hu hw)).exists
  have hdist (z : ℂ) : |smooth u n z-u z|<ε/2 := by
    simpa only [dist_eq_norm,Real.norm_eq_abs,abs_sub_comm] using hn z
  have H := PDELib.Elliptic.MaximumPrinciple.le_of_laplacian_nonneg_of_le_frontier
    (s:=s) (f:=smooth u n) (C:=C+ε/2) hs
    (smooth_contDiff hu n).continuous.continuousOn.upperSemicontinuousOn
    (fun _ _ => ((smooth_contDiff hu n).of_le (by simp)).contDiffAt)
    (fun z hz => by rw [hΔ z (subset_closure (interior_subset hz))])
    (fun z hz => by have hd := (abs_lt.mp (hdist z)).2; linarith [hb z hz]) x hx
  have hd := (abs_lt.mp (hdist x)).1
  linarith

end PDELibNextR25.WeakHarmonicMollifier
