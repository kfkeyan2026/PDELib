import PDELibNextR14.Bubble.ScaleLinearAlgebra
import PDELibNextR11.Bubble.TranslationDomain

/-!
# Actual translation Green superposition on the used lower half-line

Private PDELib R16 proofs by OpenAI Codex. The source identity is required only
where the actual improper Green integrals and compact moment are evaluated.
No global linearity of a classically chosen extension is assumed. Inherited
PDELib and Mathlib authorship and personal research-use restrictions remain.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR16.TranslationAlgebra
open PDELibNextR7.TranslationGreen (w h cw ch green)
open PDELibNextR8.TranslationHalfLine (total sourceWeight center inverse)
open PDELibNextR9.OrthogonalKernel (pairing response responseGram)
open PDELibNextR9.OrthogonalInverse (coefficient projected)
open PDELibNextR14.ScaleLinearAlgebra (prim_superposition total_superposition)

/-- Actual improper center superposition, with all moments genuinely integrable. -/
theorem center_superposition {T t a b : ℝ} (ht : t≤T) {f g q : ℝ → ℝ}
    (he : ∀s≤T, f s=a*g s+b*q s) (hg : Continuous g) (hq : Continuous q)
    (ig : IntegrableOn (sourceWeight g) (Iic T))
    (iq : IntegrableOn (sourceWeight q) (Iic T)) :
    center T f t=a*center T g t+b*center T q t := by
  obtain ⟨igw,igh⟩ := PDELibNextR8.TranslationHalfLine.moment_integrable hg ig
  obtain ⟨iqw,iqh⟩ := PDELibNextR8.TranslationHalfLine.moment_integrable hq iq
  unfold PDELibNextR8.TranslationHalfLine.center green
  rw [prim_superposition ht he hg hq cw,prim_superposition ht he hg hq ch]
  have W : total T (w*f)=a*total T (w*g)+b*total T (w*q) :=
    total_superposition he igw iqw
  have H : total T (h*f)=a*total T (h*g)+b*total T (h*q) :=
    total_superposition he igh iqh
  rw [W,H]
  ring

theorem inverse_superposition {T t a b : ℝ} (ht : t≤T) {f g q : ℝ → ℝ}
    (he : ∀s≤T, f s=a*g s+b*q s) (hg : Continuous g) (hq : Continuous q)
    (ig : IntegrableOn (sourceWeight g) (Iic T))
    (iq : IntegrableOn (sourceWeight q) (Iic T)) :
    inverse T f t=a*inverse T g t+b*inverse T q t := by
  unfold inverse
  rw [center_superposition ht he hg hq ig iq,center_superposition le_rfl he hg hq ig iq]
  ring

/-- The response coefficient depends linearly on the actual solution moment. -/
theorem coefficient_superposition {T a b : ℝ} (hT : 1≤T) {f g q : ℝ → ℝ}
    (he : ∀s≤T, f s=a*g s+b*q s) (hg : Continuous g) (hq : Continuous q)
    (ig : IntegrableOn (sourceWeight g) (Iic T))
    (iq : IntegrableOn (sourceWeight q) (Iic T)) :
    coefficient T f=a*coefficient T g+b*coefficient T q := by
  have cg : Continuous (inverse T g) := continuous_iff_continuousAt.mpr
    (fun t => (PDELibNextR8.TranslationHalfLine.inverse_deriv T t hg).continuousAt)
  have cq : Continuous (inverse T q) := continuous_iff_continuousAt.mpr
    (fun t => (PDELibNextR8.TranslationHalfLine.inverse_deriv T t hq).continuousAt)
  have P : pairing (inverse T f)=a*pairing (inverse T g)+b*pairing (inverse T q) := by
    unfold pairing PDELibBubble.Jacobi.prim
    calc
      _ = ∫s in (-1:ℝ)..1, a*(PDELibNextR7.TranslationCutoff.source s*inverse T g s)+
          b*(PDELibNextR7.TranslationCutoff.source s*inverse T q s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hs
        simp only [Pi.mul_apply,inverse_superposition (hs.2.trans hT) he hg hq ig iq]
        ring
      _ = _ := by
        simp only [←Pi.mul_apply]
        rw [intervalIntegral.integral_add
          ((PDELibNextR7.TranslationCutoff.source_continuous.mul cg).const_mul a |>.intervalIntegrable _ _)
          ((PDELibNextR7.TranslationCutoff.source_continuous.mul cq).const_mul b |>.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold coefficient
  rw [P]
  ring

/-- Actual solution-orthogonal translation inverse, not an abstract linearity premise. -/
theorem projected_superposition {T t a b : ℝ} (hT : 1≤T) (ht : t≤T)
    {f g q : ℝ → ℝ} (he : ∀s≤T, f s=a*g s+b*q s)
    (hg : Continuous g) (hq : Continuous q)
    (ig : IntegrableOn (sourceWeight g) (Iic T))
    (iq : IntegrableOn (sourceWeight q) (Iic T)) :
    projected T f t=a*projected T g t+b*projected T q t := by
  unfold projected
  rw [inverse_superposition ht he hg hq ig iq,coefficient_superposition hT he hg hq ig iq]
  ring

end PDELibNextR16.TranslationAlgebra
