import PDELibNextR21.Bubble.AnnularTest

/-!
# Genuine smoothness of Cartesian annular Fourier tests

Original private PDELib R21 proofs, 2026. Author: annular_test_r21 implementation
agent. Compact radial support removes the logarithmic and normalized-direction
singularity at the center. No extension or smoothness property is assumed.
Inherited PDELib/Mathlib attribution is retained; personal research use only.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace PDELibNextR21.AnnularTest

theorem angular_contDiffAt (ξ : ℂ) (b : Bool) (n : ℕ) {m : ℕ∞ω}
    {x : ℂ} (hx : x≠ξ) : ContDiffAt ℝ m (angular ξ b n) x := by
  have A : ContDiffAt ℝ m (fun y : ℂ => y-ξ) x :=
    contDiffAt_id.sub contDiffAt_const
  have B := A.norm ℝ (sub_ne_zero.mpr hx)
  have C : ContDiffAt ℝ m (fun y : ℂ => (‖y-ξ‖:ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x B
  have hn : (‖x-ξ‖:ℂ)≠0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have D : ContDiffAt ℝ m (fun y : ℂ => ((y-ξ)/(‖y-ξ‖:ℂ))^n) x := by
    simpa only [div_eq_mul_inv] using (A.mul (C.fun_inv hn)).pow n
  cases b
  · exact Complex.imCLM.contDiff.contDiffAt.comp x D
  · exact Complex.reCLM.contDiff.contDiffAt.comp x D

theorem test_contDiffAt_of_ne {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {η : ℝ → ℝ} {m : ℕ∞ω} (hη : ContDiff ℝ m η) (b : Bool) (n : ℕ)
    {x : ℂ} (hx : x≠ξ) : ContDiffAt ℝ m (test δ ξ η b n) x := by
  have A : ContDiffAt ℝ m (fun y : ℂ => y-ξ) x :=
    contDiffAt_id.sub contDiffAt_const
  have B := A.norm ℝ (sub_ne_zero.mpr hx)
  have C := (B.div_const δ).log
    (div_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)) hδ.ne')
  have D := (hη.contDiffAt.comp x C).mul (angular_contDiffAt ξ b n hx)
  apply D.congr_of_eventuallyEq
  filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds hx] with y hy
  exact ite_eq_right hy

/-- Any compactly supported smooth radial test gives an actual globally smooth
Cartesian Fourier test, even though logarithmic radius is singular at the center. -/
theorem test_contDiff {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {η : ℝ → ℝ} {m : ℕ∞ω}
    (hη : ContDiff ℝ m η) (hc : HasCompactSupport η) (b : Bool) (n : ℕ) :
    ContDiff ℝ m (test δ ξ η b n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x=ξ
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (test_zero_near_center hδ ξ hc b n)
  · exact test_contDiffAt_of_ne hδ ξ hη b n hx

theorem test_center_not_mem_support {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {η : ℝ → ℝ} (hc : HasCompactSupport η) (b : Bool) (n : ℕ) :
    ξ∉tsupport (test δ ξ η b n) := by
  obtain ⟨a,c,hac⟩ := compact_radial_bounds hc
  intro hx
  have H := (test_support_annulus hδ ξ hac b n hx).1
  simp only [sub_self,norm_zero] at H
  exact (not_le_of_gt (mul_pos hδ (Real.exp_pos a))) H

end PDELibNextR21.AnnularTest
