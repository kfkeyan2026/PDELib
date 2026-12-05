module

public import PDELib.Elliptic.InteriorWeakForm
public import PDELib.FunctionSpaces.Sobolev.Definitions

@[expose] public section
namespace PDELib.Elliptic
open MeasureTheory Set PDELib.FunctionSpaces
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Convert the public PDELib Sobolev witness and weak divergence identity into
the coordinate interface for an interior regularity estimate, and recover them. -/
theorem interiorWeakForm_iff (Ω : Set E) (u : E → ℝ) (G F : E → E) :
    InteriorWeakForm Ω u G F ↔
      (∃ h : Sobolev.W1pWitness 2 u Ω, h.weakGrad = G) ∧
      WeakDerivative.WeakDivergenceIdentity (fun _ => 0) F Ω := by
  constructor
  · intro h
    refine ⟨⟨⟨by norm_num, h.memLp, G, h.grad_memLp, h.weakGradient⟩, rfl⟩, ?_⟩
    intro φ hφ hc hs
    simpa using h.equilibrium φ hφ hc hs
  · rintro ⟨⟨w, rfl⟩, hF⟩
    refine ⟨w.memLp, w.weakGrad_component_memLp, w.isWeakGrad, ?_⟩
    intro φ hφ hc hs
    simpa using hF φ hφ hc hs

end PDELib.Elliptic
