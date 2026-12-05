module

public import PDELib.FunctionSpaces.WeakDerivative.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! First-order Sobolev membership with Lebesgue measure.

The exponent condition `1 ≤ p` is part of the witness. Both function and weak
gradient belong to `Lᵖ(volume.restrict Ω)`; the integration identity uses that
same measure. No arbitrary weighted measure is silently substituted for volume.
These are function representatives, not yet a normed quotient space.

Adapted from DeGiorgi's Sobolev witness layer via LE1010. Apache-2.0; see
licenses/DeGiorgi-LICENSE and DifferentialGeometry-NOTICE. Exact changes and
source hashes are recorded in the v2 Sobolev provenance report.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PDELib.FunctionSpaces.Sobolev
open PDELib.FunctionSpaces.WeakDerivative

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A first-order Sobolev representative and an explicit weak gradient.
The lower bound on the exponent guarantees genuine local integrability. -/
structure W1pWitness (p : ℝ≥0∞) (f : E → ℝ) (Ω : Set E) where
  one_le : 1 ≤ p
  memLp : MemLp f p (volume.restrict Ω)
  weakGrad : E → E
  weakGrad_component_memLp : ∀ i : Fin d,
    MemLp (fun x => weakGrad x i) p (volume.restrict Ω)
  isWeakGrad : WeakGradientIdentity weakGrad f Ω

/-- Lebesgue `W¹ᵖ` membership, with `1 ≤ p` included and a weak-gradient witness.
On open domains this is the usual distributional first-order membership. -/
def MemW1p (p : ℝ≥0∞) (f : E → ℝ) (Ω : Set E) : Prop :=
  Nonempty (W1pWitness p f Ω)

/-- First-order Hilbert-Sobolev membership of a function representative. -/
abbrev MemH1 (f : E → ℝ) (Ω : Set E) : Prop := MemW1p 2 f Ω

/-- Choose a gradient witness; different choices are a.e. equal on open domains. -/
def MemW1p.someWitness {p : ℝ≥0∞} {f : E → ℝ} {Ω : Set E}
    (hf : MemW1p p f Ω) : W1pWitness p f Ω :=
  Classical.choice hf

theorem W1pWitness.memW1p {p : ℝ≥0∞} {f : E → ℝ} {Ω : Set E}
    (w : W1pWitness p f Ω) : MemW1p p f Ω := ⟨w⟩

/-- Coordinatewise derivative witnesses are equivalent to a vector witness. -/
theorem memW1p_iff_components {p : ℝ≥0∞} {f : E → ℝ} {Ω : Set E} :
    MemW1p p f Ω ↔ 1 ≤ p ∧ MemLp f p (volume.restrict Ω) ∧
      ∀ i : Fin d, ∃ g : E → ℝ,
        MemLp g p (volume.restrict Ω) ∧ WeakPartialIdentity i g f Ω := by
  constructor
  · rintro ⟨w⟩
    exact ⟨w.one_le, w.memLp, fun i =>
      ⟨fun x => w.weakGrad x i, w.weakGrad_component_memLp i, w.isWeakGrad i⟩⟩
  · rintro ⟨hp, hf, hderiv⟩
    choose g hg hweak using hderiv
    exact ⟨{ one_le := hp
             memLp := hf
             weakGrad := fun x => WithLp.toLp 2 (fun i => g i x)
             weakGrad_component_memLp := hg
             isWeakGrad := hweak }⟩

end PDELib.FunctionSpaces.Sobolev
