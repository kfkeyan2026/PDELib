import PDELibNextR15.Bubble.WeakRemovableBasic
import PDELibNextR15.Bubble.CenterCutoff
import PDELibNextR15.Bubble.CenterIntegral
import PDELibNextR15.Bubble.PhysicalProduct

/-!
# Actual residual localization and small-disk cutoff estimates

Original private PDELib R15 proofs by OpenAI Codex, 2026. The weak residual
is localized by a constructed cutoff and bounded using its actual derivatives
and the actual area of a planar disk. No error limit or removable-center
conclusion is assumed. Preserve inherited authorship and private use scope.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR15.WeakRemovableEstimate
open WeakRemovableBasic CenterCutoff PhysicalProduct

/-- Product expansion of the actual PDE residual density. -/
theorem density_mul (u V g : ℂ → ℝ) {f β : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hβ : ContDiff ℝ 2 β) (x : ℂ) :
    density u V g (fun y => f y*β y) x=
      β x*density u V g f x+u x*f x*Laplacian.laplacian β x+
      2*u x*(fderiv ℝ f x 1*fderiv ℝ β x 1+
        fderiv ℝ f x Complex.I*fderiv ℝ β x Complex.I) := by
  unfold density adjoint
  rw [laplacian_mul hf hβ]
  ring

/-- The small localized residual is bounded by actual cutoff and test data. -/
theorem cutoff_residual_bound {Ω : Set ℂ} (hΩ : IsOpen Ω) {u V g f : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω) (hg : ContinuousOn g Ω)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω)
    {ξ : ℂ} {K η A ε : ℝ} (hK : 0≤K) (hη : 0≤η) (hA : 0≤A) (hε : 0<ε)
    (hq : ∀x, |density u V g f x|≤K)
    (hsmall : ∀x∈Metric.closedBall ξ (2*ε), |u x|≤η)
    (hfb : ∀x, |f x|≤A ∧ |fderiv ℝ f x 1|≤A ∧ |fderiv ℝ f x Complex.I|≤A) :
    |residual u V g (fun x => f x*cutoff ε ξ x)|≤
      4*Real.pi*K*ε^2+8*Real.pi*η*A*derivativeBound+
        16*Real.pi*η*A*derivativeBound*ε := by
  apply CenterIntegral.error_integral_bound hε
  · exact density_integrable hΩ hu hV hg (hf.mul (cutoff_contDiff ε ξ)) hc.mul_right
      ((tsupport_mul_subset_left).trans hs)
  · exact (density_support u V g _).trans
      ((tsupport_mul_subset_right).trans (cutoff_support hε ξ))
  · intro x hx
    rw [density_mul u V g hf (cutoff_contDiff ε ξ)]
    exact CenterIntegral.error_point_bound hK hη hA derivativeBound_nonneg hε
      (by rw [abs_of_nonneg (cutoff_nonneg ε ξ x)];exact cutoff_le_one ε ξ x)
      (hq x) (hsmall x hx) (hfb x).1 (hfb x).2.1 (hfb x).2.2
      (first_one_bound hε ξ x) (first_I_bound hε ξ x) (laplacian_bound hε ξ x)

/-- A genuine punctured weak equation localizes the complete residual inside
an arbitrarily small cutoff disk; all participating integrals are integrable. -/
theorem residual_localizes {Ω : Set ℂ} (hΩ : IsOpen Ω) {u V g : ℂ → ℝ} {ξ : ℂ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω) (hg : ContinuousOn g Ω)
    (hw : ∀ f : ℂ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ Ω →
      ξ∉tsupport f → (∫x : ℂ,u x*(Laplacian.laplacian f x+V x*f x))=∫x : ℂ,g x*f x)
    {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω)
    {ε : ℝ} (hε : 0<ε) :
    residual u V g f=residual u V g (fun x => f x*cutoff ε ξ x) := by
  let β := cutoff ε ξ
  let k := truncated f β
  have hk : ContDiff ℝ 2 k := truncated_contDiff hf (cutoff_contDiff ε ξ)
  have hkc : HasCompactSupport k := truncated_compact hc
  have hks : tsupport k ⊆ Ω := (truncated_support f β).trans hs
  have hkξ : ξ∉tsupport k := truncated_avoids_center (cutoff_eventually_one hε ξ)
  have hz : residual u V g k=0 := by
    rw [residual_eq_sub hΩ hu hV hg hk hkc hks]
    exact sub_eq_zero.mpr (hw k hk hkc hks hkξ)
  have hβ : ContDiff ℝ 2 (fun x => f x*β x) := hf.mul (cutoff_contDiff ε ξ)
  have hβc : HasCompactSupport (fun x => f x*β x) := hc.mul_right
  have hβs : tsupport (fun x => f x*β x) ⊆ Ω := tsupport_mul_subset_left.trans hs
  have he : f=k+(fun x => f x*β x) := by
    funext x
    simp only [k,truncated,Pi.add_apply]
    ring
  calc
    residual u V g f = residual u V g (k+(fun x => f x*β x)) := congrArg _ he
    _ = residual u V g k+residual u V g (fun x => f x*β x) := by
      unfold WeakRemovableBasic.residual
      simp_rw [density_add u V g hk hβ]
      exact integral_add (density_integrable hΩ hu hV hg hk hkc hks)
        (density_integrable hΩ hu hV hg hβ hβc hβs)
    _ = _ := by rw [hz,zero_add]

end PDELibNextR15.WeakRemovableEstimate
