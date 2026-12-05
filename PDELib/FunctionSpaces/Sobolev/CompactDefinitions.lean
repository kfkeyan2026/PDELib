module

public import PDELib.FunctionSpaces.Sobolev.Smooth
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Zero-boundary Sobolev membership via actual smooth approximation.
Adapted from DifferentialGeometry/External/DeGiorgi/SobolevSpace/Witnesses.lean,
commit fd2f07fba4c6c102ba626c59153ad98da8f0d442. Apache-2.0; see the retained
DifferentialGeometry and DeGiorgi licenses and NOTICE.
The approximation is an explicit density hypothesis, not a compactness assumption.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace PDELib.FunctionSpaces.Sobolev

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Zero-trace membership: smooth functions supported inside the domain converge
in the function and each weak-gradient component in the Lebesgue `Lᵖ` norm.
The Sobolev witness includes `1 ≤ p`; no extension-domain assumption is hidden. -/
def MemW01p (p : ℝ≥0∞) (f : E → ℝ) (Ω : Set E) : Prop :=
  MemW1p p f Ω ∧
  ∃ (hw : W1pWitness p f Ω) (φ : ℕ → E → ℝ),
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
    (∀ n, HasCompactSupport (φ n)) ∧
    (∀ n, tsupport (φ n) ⊆ Ω) ∧
    Tendsto (fun n => eLpNorm (fun x => φ n x - f x) p (volume.restrict Ω))
      atTop (nhds 0) ∧
    ∀ i : Fin d,
      Tendsto (fun n => eLpNorm
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
        p (volume.restrict Ω)) atTop (nhds 0)

/-- Zero-trace `H¹` membership of a representative. -/
abbrev MemH01 (f : E → ℝ) (Ω : Set E) : Prop := MemW01p 2 f Ω

theorem MemW01p.memW1p {p : ℝ≥0∞} {f : E → ℝ} {Ω : Set E}
    (hf : MemW01p p f Ω) : MemW1p p f Ω := hf.1

end PDELib.FunctionSpaces.Sobolev
