import PDELibNextR19.Bubble.ScaleUniqueness
import PDELibNextR13.Bubble.ScaleUniform

/-!
# Identification with the actual bounded orthogonal scale inverse

Original private PDELib R19 proofs by OpenAI Codex, 2026. This connects the new
bounded ODE uniqueness theorem to the R13 constructed Green inverse, retaining
all inherited provenance and authorship. The actual inverse's derivative,
equation, trace, compact moment and uniform estimate discharge the comparison
conditions. Private research use; no external publication.
-/

noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR19.ScaleUniqueInverse
open PDELibBubble.Jacobi
open PDELibBubble.HalfLine (weight total)
open PDELibNextR12
open PDELibNextR13
open ScaleSource (source)
open ScaleResolvent (moment threshold)
open ScaleOrthogonal (solution multiplier)

/-- The explicit derivative of the actual solution-orthogonal scale inverse. -/
def solutionSlope (T : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ScaleOrthogonal.inverseSlope T (ScaleSource.project T g) t-
    ScaleOrthogonal.correction T g*ScaleOrthogonal.inverseSlope T source t

theorem solution_hasDeriv (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (solution T g) (solutionSlope T g t) t :=
  ScaleOrthogonal.solution_hasDeriv T t hg

theorem solutionSlope_hasDeriv (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (solutionSlope T g)
      (g t-2*p t*solution T g t-multiplier T g*source t) t := by
  convert (ScaleOrthogonal.slope_hasDeriv T t (ScaleSource.project_continuous T hg)).sub
    ((ScaleOrthogonal.slope_hasDeriv T t ScaleSource.source_continuous).const_mul
      (ScaleOrthogonal.correction T g)) using 1
  · rfl
  · dsimp [ScaleSource.project,ScaleOrthogonal.solution,ScaleOrthogonal.multiplier,
      ScaleSource.solution,ScaleResolvent.response]
    ring

/-- Every bounded classical solution with zero trace and actual compact moment
equals the constructed inverse, including equality of its actual multiplier. -/
theorem unique {T c M : ℝ} {g u du : ℝ → ℝ} (hT : threshold ≤ T)
    (hg : Continuous g) (hi : IntegrableOn (weight g) (Iic T))
    (D : ∀ x ≤ T, HasDerivAt u (du x) x)
    (DD : ∀ x ≤ T, HasDerivAt du (g x-2*p x*u x-c*source x) x)
    (hb : ∀ t ≤ T, |u t| ≤ M) (htrace : u T = 0) (hm : moment u = 0) :
    c = multiplier T g ∧ ∀ t ≤ T, u t = solution T g t := by
  apply ScaleUniqueness.same_source hT D DD
    (fun t _ => solution_hasDeriv T t hg)
    (fun t _ => solutionSlope_hasDeriv T t hg) hb
    (fun t ht => ScaleUniform.solution_bound hT ht hg hi)
  · rw [htrace,ScaleOrthogonal.solution_trace hT]
  · rw [hm,ScaleOrthogonal.solution_orthogonal hT hg]

end PDELibNextR19.ScaleUniqueInverse
