import PDELibNextR19.Bubble.TranslationUniqueness

/-!
# Identification with the actual bounded orthogonal translation inverse

Original private PDELib R19 proofs by OpenAI Codex, 2026. The new bounded
classical uniqueness theorem is applied to the actual R9/R10 improper Green
construction and its proved uniform estimate. All inherited authorship and
mathlib acknowledgments are retained. No endpoint Wronskian limit, derivative
bound, inverse identity or existence assumption is supplied by the caller.
This is a single classical channel, not general-domain weak PDE inversion.
Private research use; no external publication.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR19.TranslationUniqueInverse
open PDELibBubble.Jacobi (p)
open PDELibNextR7.TranslationCutoff (source)
open PDELibNextR9.OrthogonalKernel (pairing)
open PDELibNextR9.OrthogonalInverse
open PDELibNextR8.TranslationHalfLine (sourceWeight)

/-- Bounded actual solutions coincide with the constructed orthogonal inverse,
including its actual cutoff multiplier. -/
theorem unique {T c M : ℝ} {g u du : ℝ → ℝ} (hT : 1≤T)
    (hg : Continuous g) (hi : IntegrableOn (sourceWeight g) (Iic T))
    (D : ∀ x≤T, HasDerivAt u (du x) x)
    (DD : ∀ x≤T, HasDerivAt du ((1-2*p x)*u x+g x-c*source x) x)
    (hb : ∀ t≤T, |u t|≤M) (htrace : u T=0) (hm : pairing u=0) :
    c=coefficient T g ∧ ∀ t≤T, u t=projected T g t := by
  apply TranslationUniqueness.same_source hT D DD
    (fun t _ => projected_deriv T t hg)
    (fun t _ => projected_second_deriv T t hg) hb
    (fun t ht => PDELibNextR10.OrthogonalUniform.uniform_bound hT ht hg hi)
  · rw [htrace,trace]
  · rw [hm,solution_orthogonal hT hg]

end PDELibNextR19.TranslationUniqueInverse
