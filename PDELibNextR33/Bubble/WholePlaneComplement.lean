import PDELibNextR33.Bubble.WholePlaneKernel
import PDELibNextR33.Bubble.WholePlaneMembership

/-!
# Complete whole-plane kernel classification with the original physical moments

Original private PDELib R33 proofs by OpenAI Codex /root, 2026.
Combines the genuine bounded continuous weak-kernel classification with the
evaluated physical area Gram matrix. There are no assumed projection, modal
equation, differentiability, or kernel-spanning hypotheses. The actual three
moments determine every field in the whole-plane kernel, and their joint zero
set contains only zero. This is the limiting planar operator, not a proof of
compactness or a uniform inverse on a concentrating bounded domain.
Retain all inherited PDELib, Mathlib and DifferentialGeometry author/source
notices. Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set MeasureTheory
namespace PDELibNextR33.WholePlaneComplement
open PDELibNextR28.BubbleMomentModes
open JacobiMoments

/-- Exact coefficients are the three original area moments divided by their
proved positive Gram constants. -/
theorem representation {δ M : ℝ} (hδ : 0 < δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) (hb : ∀ x, |u x| ≤ M) (hw : WholePlaneWeak.Equation δ ξ u) :
    u = combination δ ξ (amplitude δ ξ u) := by
  obtain ⟨a,ha⟩ := WholePlaneKernel.kernel_span hδ ξ hu hb hw
  have he : u=combination δ ξ a := funext ha
  rw [he,amplitude_combination hδ ξ a]

/-- Both directions: the complete bounded continuous weak kernel is precisely
the actual three-dimensional rational Jacobi span. -/
theorem kernel_iff {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) (u : ℂ → ℝ) :
    (Continuous u ∧ (∃ M : ℝ, ∀ x, |u x| ≤ M) ∧ WholePlaneWeak.Equation δ ξ u) ↔
      ∃ a : Fin 3 → ℝ, u=combination δ ξ a := by
  constructor
  · rintro ⟨hu,⟨M,hb⟩,hw⟩
    exact ⟨amplitude δ ξ u,representation hδ ξ hu hb hw⟩
  · rintro ⟨a,rfl⟩
    exact ⟨combination_continuous hδ ξ a,
      ⟨∑ i : Fin 3,|a i|,combination_abs_le hδ ξ a⟩,
      WholePlaneMembership.combination_mem hδ ξ a⟩

theorem unique_representation {δ M : ℝ} (hδ : 0 < δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) (hb : ∀ x, |u x| ≤ M) (hw : WholePlaneWeak.Equation δ ξ u) :
    ∃! a : Fin 3 → ℝ, u=combination δ ξ a := by
  refine ⟨amplitude δ ξ u,representation hδ ξ hu hb hw,?_⟩
  intro a ha
  exact combination_injective hδ ξ (ha.symm.trans (representation hδ ξ hu hb hw))

/-- The original three physical area constraints remove the complete bounded
continuous weak kernel, without an artificial outer trace. -/
theorem zero_of_moments {δ M : ℝ} (hδ : 0 < δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) (hb : ∀ x, |u x| ≤ M) (hw : WholePlaneWeak.Equation δ ξ u)
    (hm : ∀ i : Fin 3, (∫ x,weight δ ξ i x*u x)=0) : u=0 := by
  have ha : amplitude δ ξ u=0 := by
    funext i
    simp only [amplitude,hm i,zero_div,Pi.zero_apply]
  rw [representation hδ ξ hu hb hw,ha]
  funext x
  simp [combination]

/-- Smoothness of a bounded continuous weak kernel is a consequence of its
complete classification, not an assumption in the classification theorem. -/
theorem kernel_smooth {δ M : ℝ} (hδ : 0 < δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) (hb : ∀ x, |u x| ≤ M) (hw : WholePlaneWeak.Equation δ ξ u)
    (n : ℕ∞) : ContDiff ℝ n u := by
  rw [representation hδ ξ hu hb hw]
  exact ContDiff.sum (fun i _ => contDiff_const.mul
    (PDELibNextR29.SmoothBubbleBasis.jacobi_smooth hδ ξ i n))

/-- An actual quantitative bound within the entire kernel by its three actual
physical moments. It is not a residual estimate on the complement. -/
theorem bound_by_moments {δ M : ℝ} (hδ : 0 < δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) (hb : ∀ x, |u x| ≤ M) (hw : WholePlaneWeak.Equation δ ξ u)
    (x : ℂ) : |u x| ≤ ∑ i : Fin 3, |amplitude δ ξ u i| := by
  conv_lhs => rw [representation hδ ξ hu hb hw]
  exact combination_abs_le hδ ξ (amplitude δ ξ u) x

end PDELibNextR33.WholePlaneComplement
