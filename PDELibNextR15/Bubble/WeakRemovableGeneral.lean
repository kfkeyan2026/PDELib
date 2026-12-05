import PDELibNextR15.Bubble.WeakRemovable
import PDELibNextR15.Bubble.LaplacianMean

/-!
# Weak center removal with an arbitrary continuous center value

Original private PDELib R15 proofs by OpenAI Codex, 2026. Subtracting the actual
center value reduces to the proved zero-center theorem. The source is changed
by precisely `V * u ξ`; the compact-test Laplacian integral is proved zero by
the pinned DifferentialGeometry integration-by-parts theorem. No decay rate,
vanishing defect or zero value of the original field is assumed. This general
local theorem does not construct a general-domain or all-mode Dirichlet inverse.
Preserve inherited author/source notices and private research-use scope.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR15.WeakRemovableGeneral
open PDELibNextR15.WeakRemovableBasic

/-- A punctured weak equation with locally continuous field, potential and
source extends across the center, regardless of the actual center value. -/
theorem weak_eq {Ω : Set ℂ} (hΩ : IsOpen Ω) {ξ : ℂ} (hξ : ξ∈Ω)
    {u V g : ℂ → ℝ} (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω)
    (hg : ContinuousOn g Ω)
    (hw : ∀ f : ℂ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      tsupport f ⊆ Ω → ξ∉tsupport f →
      (∫x : ℂ,u x*(Laplacian.laplacian f x+V x*f x))=∫x : ℂ,g x*f x)
    {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ω) :
    (∫x : ℂ,u x*(Laplacian.laplacian f x+V x*f x))=∫x : ℂ,g x*f x := by
  have hu' : ContinuousOn (fun x => u x-u ξ) Ω := hu.sub continuousOn_const
  have hg' : ContinuousOn (fun x => g x-V x*u ξ) Ω := hg.sub (hV.mul continuousOn_const)
  have hw' : ∀ φ : ℂ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → ξ∉tsupport φ →
      (∫x : ℂ,(u x-u ξ)*(Laplacian.laplacian φ x+V x*φ x))=
        ∫x : ℂ,(g x-V x*u ξ)*φ x := by
    intro φ hφ hcφ hsφ hξφ
    exact (LaplacianMean.weak_eq_shift_iff hΩ hu hV hg hφ hcφ hsφ (u ξ)).2
      (hw φ hφ hcφ hsφ hξφ)
  have H := WeakRemovable.weak_eq hΩ hξ hu' hV hg' (by simp) hw' hf hc hs
  exact (LaplacianMean.weak_eq_shift_iff hΩ hu hV hg hf hc hs (u ξ)).1 H

/-- Both actual volume pairings are integrable and equal even for tests whose
support contains the center. All coefficient assumptions remain local. -/
theorem weak_eq_integrable {Ω : Set ℂ} (hΩ : IsOpen Ω) {ξ : ℂ} (hξ : ξ∈Ω)
    {u V g : ℂ → ℝ} (hu : ContinuousOn u Ω) (hV : ContinuousOn V Ω)
    (hg : ContinuousOn g Ω)
    (hw : ∀ f : ℂ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      tsupport f ⊆ Ω → ξ∉tsupport f →
      (∫x : ℂ,u x*(Laplacian.laplacian f x+V x*f x))=∫x : ℂ,g x*f x)
    {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ω) :
    Integrable (fun x : ℂ => u x*(Laplacian.laplacian f x+V x*f x)) ∧
      Integrable (fun x : ℂ => g x*f x) ∧
      (∫x : ℂ,u x*(Laplacian.laplacian f x+V x*f x))=∫x : ℂ,g x*f x := by
  obtain ⟨hi₁,hi₂⟩ := pairings_integrable hΩ hu hV hg hf hc hs
  exact ⟨hi₁,hi₂,weak_eq hΩ hξ hu hV hg hw hf hc hs⟩

end PDELibNextR15.WeakRemovableGeneral
