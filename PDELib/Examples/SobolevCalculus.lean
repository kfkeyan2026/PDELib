module

public import PDELib.FunctionSpaces.Sobolev.Algebra
public import PDELib.FunctionSpaces.Sobolev.Local

/-! Reuse of Sobolev witnesses in a linear combination, including the actual
weak-gradient formula and the domain-local integrability interface. -/

@[expose] public noncomputable section
open Set
open scoped ENNReal

namespace PDELib.Examples
open FunctionSpaces.Sobolev

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A linear combination is Sobolev and its weak derivative is the matching
linear combination, with local integrability on the domain included. -/
theorem sobolev_linear_combination {p : ℝ≥0∞} {Ω : Set E} {f g : E → ℝ}
    (w : W1pWitness p f Ω) (v : W1pWitness p g Ω) (c : ℝ) :
    MemW1p p (fun x => f x + c * g x) Ω ∧
      ∀ i : Fin d, HasWeakPartialOn i
        (fun x => w.weakGrad x i + c * v.weakGrad x i)
        (fun x => f x + c * g x) Ω := by
  let z := w.add (v.smul c)
  refine ⟨z.memW1p, fun i => ?_⟩
  exact z.hasWeakPartialOn i

end PDELib.Examples
