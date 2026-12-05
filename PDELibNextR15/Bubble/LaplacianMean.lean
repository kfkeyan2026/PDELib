import PDELibNextR15.Bubble.WeakRemovableBasic
import PDELib.External.DifferentialGeometry.Analysis.Integration.Integral.Laplacian

/-!
# Zero integral of the genuine compact-test Laplacian and constant shifts

Original private PDELib R15 proofs by OpenAI Codex, 2026. We reuse the pinned
DifferentialGeometry integration-by-parts theorem (qinz1yang, Apache-2.0,
fd2f07fba4c6c102ba626c59153ad98da8f0d442) to justify removal of a constant center
value. The inhomogeneous source changes by the actual potential times that
constant. No center-zero assumption is silently imposed on the original field.
Retain all inherited source/author notices and personal research-use scope.
-/
noncomputable section
open Real Set MeasureTheory InnerProductSpace
namespace PDELibNextR15.LaplacianMean
open PDELibNextR14.PhysicalWeakGeometry
open PDELibNextR15.WeakRemovableBasic

/-- The actual Laplacian of a compact C² test is genuinely integrable. -/
theorem laplacian_integrable {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : Integrable (Laplacian.laplacian f) :=
  (laplacian_continuous hf).integrable_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _) laplacian_support)

/-- Its integral vanishes by genuine twice integration by parts against 1. -/
theorem laplacian_integral_zero {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : (∫ x : ℂ, Laplacian.laplacian f x)=0 := by
  have H := PDELib.External.DifferentialGeometry.Analysis.integral_smul_laplacian_eq_integral_laplacian_smul
    (μ:=volume) (φ:=f) (f:=fun _ : ℂ => (1:ℝ)) hf hc (fun _ _ => contDiffAt_const)
  simpa only [laplacian_const,Pi.zero_apply,smul_eq_mul,mul_zero,mul_one,integral_zero] using H.symm

/-- Constant shifts of the unknown require this exact change of source. -/
theorem density_shift (u V g f : ℂ → ℝ) (c : ℝ) (x : ℂ) :
    density (fun z => u z-c) V (fun z => g z-V z*c) f x=
      density u V g f x-c*Laplacian.laplacian f x := by
  simp only [density,WeakRemovableBasic.adjoint]
  ring

/-- For the actual compact-test residual, the source-corrected constant shift
has exactly the same integral. Only local continuity on the test domain is used. -/
theorem residual_shift {Ω : Set ℂ} (hΩ : IsOpen Ω) {u V g f : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω) (hg : ContinuousOn g Ω)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) (c : ℝ) :
    residual (fun z => u z-c) V (fun z => g z-V z*c) f=residual u V g f := by
  unfold WeakRemovableBasic.residual
  simp_rw [density_shift]
  rw [integral_sub (density_integrable hΩ hu hV hg hf hc hs)
      ((laplacian_integrable hf hc).const_mul c),integral_const_mul,
    laplacian_integral_zero hf hc,mul_zero,sub_zero]

/-- The complete weak equation is equivalent under a constant shift and its
required source transformation; this is not an extra PDE hypothesis. -/
theorem weak_eq_shift_iff {Ω : Set ℂ} (hΩ : IsOpen Ω) {u V g f : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω) (hg : ContinuousOn g Ω)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) (c : ℝ) :
    ((∫ x : ℂ,(u x-c)*(Laplacian.laplacian f x+V x*f x))=
      ∫ x : ℂ,(g x-V x*c)*f x) ↔
    ((∫ x : ℂ,u x*(Laplacian.laplacian f x+V x*f x))=∫ x : ℂ,g x*f x) := by
  have hu' : ContinuousOn (fun z => u z-c) Ω := hu.sub continuousOn_const
  have hg' : ContinuousOn (fun z => g z-V z*c) Ω := hg.sub (hV.mul continuousOn_const)
  change ((∫ x : ℂ,(u x-c)*WeakRemovableBasic.adjoint V f x)=
      ∫ x : ℂ,(g x-V x*c)*f x) ↔
    ((∫ x : ℂ,u x*WeakRemovableBasic.adjoint V f x)=∫ x : ℂ,g x*f x)
  have E1 := residual_eq_sub hΩ hu' hV hg' hf hc hs
  have E2 := residual_eq_sub hΩ hu hV hg hf hc hs
  rw [residual_shift hΩ hu hV hg hf hc hs c] at E1
  constructor
  · intro hw
    exact sub_eq_zero.mp (E2.symm.trans (E1.trans (sub_eq_zero.mpr hw)))
  · intro hw
    exact sub_eq_zero.mp (E1.symm.trans (E2.trans (sub_eq_zero.mpr hw)))

end PDELibNextR15.LaplacianMean
