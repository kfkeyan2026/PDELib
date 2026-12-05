module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Coordinate interface for a homogeneous divergence-form equation tested on smooth
compactly supported functions. The flux and the weak gradient may be merely measurable. -/

@[expose] public section
namespace PDELib.Elliptic
open MeasureTheory Set
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The Sobolev and distributional identities on an open set, with a displayed gradient
and flux. The definition itself is meaningful on any set. -/
structure InteriorWeakForm (Ω : Set E) (u : E → ℝ) (G F : E → E) : Prop where
  memLp : MemLp u 2 (volume.restrict Ω)
  grad_memLp : ∀ i : Fin d, MemLp (fun x => G x i) 2 (volume.restrict Ω)
  weakGradient : ∀ (i : Fin d) (φ : E → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      -∫ x in Ω, G x i * φ x
  equilibrium : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, (∑ i, F x i * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) = 0

end PDELib.Elliptic
