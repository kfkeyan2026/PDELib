import PDELibNextR14.Bubble.PhysicalWeakGeometry
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Actual compact weak residuals with locally continuous coefficients

Original private PDELib R15 proofs by OpenAI Codex, 2026. The residual uses the
actual complex-plane Laplacian and volume integral. Continuity and integrability
come from the genuine compact test support, without global coefficient
regularity assumptions. Inherited authorship and private research scope remain.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR15.WeakRemovableBasic
open PDELibNextR14.PhysicalWeakGeometry

def adjoint (V f : ℂ → ℝ) (x : ℂ) : ℝ := Laplacian.laplacian f x+V x*f x

def density (u V g f : ℂ → ℝ) (x : ℂ) : ℝ := u x*adjoint V f x-g x*f x

def residual (u V g f : ℂ → ℝ) : ℝ := ∫ x : ℂ, density u V g f x

theorem adjoint_support (V f : ℂ → ℝ) : tsupport (adjoint V f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra H
  exact hx (by simp [adjoint,laplacian_zero_off_support H,image_eq_zero_of_notMem_tsupport H])

theorem density_support (u V g f : ℂ → ℝ) : tsupport (density u V g f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra H
  exact hx (by simp [density,adjoint,laplacian_zero_off_support H,image_eq_zero_of_notMem_tsupport H])

theorem adjoint_continuous {Ω : Set ℂ} (hΩ : IsOpen Ω) {V f : ℂ → ℝ}
    (hV : ContinuousOn V Ω) (hf : ContDiff ℝ 2 f) (hs : tsupport f ⊆ Ω) :
    Continuous (adjoint V f) := by
  apply (laplacian_continuous hf).add
  apply continuous_mul_on_support hf.continuous
  intro x hx
  exact hV.continuousAt (hΩ.mem_nhds (hs hx))

theorem density_continuous {Ω : Set ℂ} (hΩ : IsOpen Ω) {u V g f : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω) (hg : ContinuousOn g Ω)
    (hf : ContDiff ℝ 2 f) (hs : tsupport f ⊆ Ω) : Continuous (density u V g f) := by
  apply Continuous.sub
  · apply continuous_mul_on_support (adjoint_continuous hΩ hV hf hs)
    intro x hx
    exact hu.continuousAt (hΩ.mem_nhds (hs (adjoint_support V f hx)))
  · apply continuous_mul_on_support hf.continuous
    intro x hx
    exact hg.continuousAt (hΩ.mem_nhds (hs hx))

theorem density_compact (u V g : ℂ → ℝ) {f : ℂ → ℝ} (hs : HasCompactSupport f) :
    HasCompactSupport (density u V g f) :=
  hs.of_isClosed_subset (isClosed_tsupport _) (density_support u V g f)

theorem density_integrable {Ω : Set ℂ} (hΩ : IsOpen Ω) {u V g f : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω) (hg : ContinuousOn g Ω)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) :
    Integrable (density u V g f) :=
  (density_continuous hΩ hu hV hg hf hs).integrable_of_hasCompactSupport
    (density_compact u V g hc)

theorem pairings_integrable {Ω : Set ℂ} (hΩ : IsOpen Ω) {u V g f : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω) (hg : ContinuousOn g Ω)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) :
    Integrable (fun x => u x*adjoint V f x) ∧ Integrable (fun x => g x*f x) := by
  constructor
  · have ha := adjoint_continuous hΩ hV hf hs
    have hac : HasCompactSupport (adjoint V f) :=
      hc.of_isClosed_subset (isClosed_tsupport _) (adjoint_support V f)
    apply (continuous_mul_on_support ha ?_).integrable_of_hasCompactSupport hac.mul_left
    intro x hx
    exact hu.continuousAt (hΩ.mem_nhds (hs (adjoint_support V f hx)))
  · apply (continuous_mul_on_support hf.continuous ?_).integrable_of_hasCompactSupport hc.mul_left
    intro x hx
    exact hg.continuousAt (hΩ.mem_nhds (hs hx))

theorem residual_eq_sub {Ω : Set ℂ} (hΩ : IsOpen Ω) {u V g f : ℂ → ℝ}
    (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω) (hg : ContinuousOn g Ω)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) :
    residual u V g f=(∫ x : ℂ,u x*adjoint V f x)-(∫ x : ℂ,g x*f x) := by
  obtain ⟨h1,h2⟩ := pairings_integrable hΩ hu hV hg hf hc hs
  exact integral_sub h1 h2

theorem density_add (u V g : ℂ → ℝ) {f k : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hk : ContDiff ℝ 2 k) (x : ℂ) :
    density u V g (f+k) x=density u V g f x+density u V g k x := by
  rw [density,adjoint,(hf.contDiffAt).laplacian_add hk.contDiffAt]
  simp only [Pi.add_apply,density,adjoint]
  ring

/-- Actual compact C² tests and their first derivatives have a common bound. -/
theorem test_bounds {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    ∃ A : ℝ, 0≤A ∧ ∀ x : ℂ, |f x|≤A ∧
      |fderiv ℝ f x 1|≤A ∧ |fderiv ℝ f x Complex.I|≤A := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hf.continuous
  obtain ⟨D,hD⟩ := (hs.fderiv ℝ).exists_bound_of_continuous
    (hf.fderiv_right (m:=1) (by norm_num)).continuous
  refine ⟨max 0 (max C D),le_max_left _ _,?_⟩
  intro x
  have hD' : ‖fderiv ℝ f x‖≤max 0 (max C D) :=
    (hD x).trans ((le_max_right C D).trans (le_max_right 0 _))
  refine ⟨?_,?_,?_⟩
  · simpa only [Real.norm_eq_abs] using
      (hC x).trans ((le_max_left C D).trans (le_max_right 0 _))
  · simpa only [Real.norm_eq_abs,norm_one,mul_one] using
      ((fderiv ℝ f x).le_opNorm 1).trans (mul_le_mul_of_nonneg_right hD' (norm_nonneg (1:ℂ)))
  · simpa only [Real.norm_eq_abs,Complex.norm_I,mul_one] using
      ((fderiv ℝ f x).le_opNorm Complex.I).trans (mul_le_mul_of_nonneg_right hD' (norm_nonneg Complex.I))

end PDELibNextR15.WeakRemovableBasic
