import PDELibNextR14.Bubble.PhysicalWeakGeometry
import PDELib.External.DifferentialGeometry.Analysis.Integration.Integral.Laplacian

/-!
# The actual Liouville bubble equation, including the center and weak pairings

Original private PDELib R18 proofs by OpenAI Codex /uniqueness_r18. The actual
moving bubble, classical derivatives and exponential density are the accepted
R7 construction. Integration by parts reuses the attributed Apache-2.0
DifferentialGeometry module from qinz1yang/differential-geometry at
fd2f07fba4c6c102ba626c59153ad98da8f0d442. See its source header and the existing
licenses and provenance. Every pairing below has a separate integrability
proof; compactly supported tests may contain the bubble center. Personal
research use only, with all inherited source and author acknowledgements.
-/
noncomputable section
open Real Set MeasureTheory InnerProductSpace
namespace PDELibNextR18.BubbleWeak
open PDELibNextR7.MovingProjection
open PDELibNextR14.PhysicalWeakGeometry

/-- Classical C² regularity of the actual full-plane bubble at every point. -/
theorem smooth {a : ℝ} (ha : 0<a) (ξ : ℂ) :
    ContDiff ℝ 2 (wholeBubble a ξ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact contDiffAt_const.add (core_smooth ha ξ x)

/-- The classical equation holds at the center as well as away from it. -/
theorem laplacian {a : ℝ} (ha : 0<a) (ξ x : ℂ) :
    Laplacian.laplacian (wholeBubble a ξ) x= -Real.exp (wholeBubble a ξ x) := by
  have H := (contDiffAt_const (c:=Real.log (8*a))).laplacian_add (core_smooth ha ξ x)
  change Laplacian.laplacian ((fun _ : ℂ => Real.log (8*a))+core a ξ) x=_ at H
  change Laplacian.laplacian ((fun _ : ℂ => Real.log (8*a))+core a ξ) x=_
  rw [H,laplacian_const,Pi.zero_apply,zero_add,wholeBubble_density ha]
  linarith [core_laplacian ha ξ x]

/-- Both actual volume pairings are integrable and satisfy the bubble weak PDE. -/
theorem weak_integrable {a : ℝ} (ha : 0<a) (ξ : ℂ) {f : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    Integrable (fun x : ℂ => wholeBubble a ξ x*Laplacian.laplacian f x) ∧
    Integrable (fun x : ℂ => Real.exp (wholeBubble a ξ x)*f x) ∧
    (∫x : ℂ,wholeBubble a ξ x*Laplacian.laplacian f x)+
      (∫x : ℂ,Real.exp (wholeBubble a ξ x)*f x)=0 := by
  have hc := wholeBubble_continuous ha ξ
  have hl : HasCompactSupport (Laplacian.laplacian f) :=
    hs.of_isClosed_subset (isClosed_tsupport _) laplacian_support
  have hi : Integrable (fun x : ℂ => wholeBubble a ξ x*Laplacian.laplacian f x) :=
    (hc.mul (laplacian_continuous hf)).integrable_of_hasCompactSupport hl.mul_left
  have he : Integrable (fun x : ℂ => Real.exp (wholeBubble a ξ x)*f x) :=
    ((Real.continuous_exp.comp hc).mul hf.continuous).integrable_of_hasCompactSupport hs.mul_left
  refine ⟨hi,he,?_⟩
  have H := PDELib.External.DifferentialGeometry.Analysis.integral_smul_laplacian_eq_integral_laplacian_smul
    (μ:=volume) (f:=wholeBubble a ξ) hf hs (fun x _ => (smooth ha ξ).contDiffAt)
  simp only [smul_eq_mul,laplacian ha ξ] at H
  have A : (∫x : ℂ,f x * -Real.exp (wholeBubble a ξ x))=
      -(∫x : ℂ,Real.exp (wholeBubble a ξ x)*f x) := by
    simp_rw [mul_neg,mul_comm (f _) (Real.exp _)]
    exact integral_neg _
  have B : (∫x : ℂ,Laplacian.laplacian f x*wholeBubble a ξ x)=
      ∫x : ℂ,wholeBubble a ξ x*Laplacian.laplacian f x := by
    congr 1
    funext x
    ring
  rw [A,B] at H
  linarith

/-- Weak Liouville equation for arbitrary compactly supported C² tests. -/
theorem weak {a : ℝ} (ha : 0<a) (ξ : ℂ) {f : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    (∫x : ℂ,wholeBubble a ξ x*Laplacian.laplacian f x)+
      (∫x : ℂ,Real.exp (wholeBubble a ξ x)*f x)=0 :=
  (weak_integrable ha ξ hf hs).2.2

end PDELibNextR18.BubbleWeak
