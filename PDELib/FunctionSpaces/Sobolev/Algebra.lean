module

public import PDELib.FunctionSpaces.Sobolev.Basic

/-! Algebra and restriction of first-order Sobolev representatives.
The original `p = 2` witness operations are generalized to every `1 ≤ p`.
No extension by zero across a boundary is asserted here. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PDELib.FunctionSpaces.Sobolev
open PDELib.FunctionSpaces.WeakDerivative

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

namespace W1pWitness
variable {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {f g : EuclideanSpace ℝ (Fin d) → ℝ}

def zero (hp : 1 ≤ p) (Ω : Set E) : W1pWitness p (fun _ : E => 0) Ω where
  one_le := hp
  memLp := by simp
  weakGrad := fun _ => 0
  weakGrad_component_memLp := by intro i; simp
  isWeakGrad := by
    intro i φ _ _ _
    simp

def add (w : W1pWitness p f Ω) (v : W1pWitness p g Ω) :
    W1pWitness p (f + g) Ω where
  one_le := w.one_le
  memLp := w.memLp.add v.memLp
  weakGrad := fun x => w.weakGrad x + v.weakGrad x
  weakGrad_component_memLp := fun i =>
    (w.weakGrad_component_memLp i).add (v.weakGrad_component_memLp i)
  isWeakGrad := fun i =>
    (w.hasWeakPartial i).add (v.hasWeakPartial i) |>.identity

def smul (w : W1pWitness p f Ω) (c : ℝ) :
    W1pWitness p (fun x => c • f x) Ω where
  one_le := w.one_le
  memLp := w.memLp.const_smul c
  weakGrad := fun x => c • w.weakGrad x
  weakGrad_component_memLp := fun i => (w.weakGrad_component_memLp i).const_smul c
  isWeakGrad := fun i => (w.isWeakGrad i).const_smul c

def neg (w : W1pWitness p f Ω) : W1pWitness p (-f) Ω := by
  convert w.smul (-1) using 1
  ext x
  simp

def sub (w : W1pWitness p f Ω) (v : W1pWitness p g Ω) :
    W1pWitness p (f - g) Ω := by
  simpa only [sub_eq_add_neg] using w.add v.neg

/-- Restriction keeps the same gradient and changes the integration domain. -/
def restrict (w : W1pWitness p f Ω) {U : Set E}
    (hU : IsOpen U) (hUΩ : U ⊆ Ω) : W1pWitness p f U where
  one_le := w.one_le
  memLp := w.memLp.mono_measure (Measure.restrict_mono_set volume hUΩ)
  weakGrad := w.weakGrad
  weakGrad_component_memLp := fun i =>
    (w.weakGrad_component_memLp i).mono_measure (Measure.restrict_mono_set volume hUΩ)
  isWeakGrad := fun i => (w.isWeakGrad i).restrict hU hUΩ

/-- Change the function representative on a null set, keeping the displayed gradient. -/
def congr_ae (w : W1pWitness p f Ω) (hfg : f =ᵐ[volume.restrict Ω] g) :
    W1pWitness p g Ω where
  one_le := w.one_le
  memLp := w.memLp.ae_eq hfg
  weakGrad := w.weakGrad
  weakGrad_component_memLp := w.weakGrad_component_memLp
  isWeakGrad := fun i => (w.isWeakGrad i).congr_ae hfg Filter.EventuallyEq.rfl

theorem weakGrad_ae_eq_of_ae_eq {q : ℝ≥0∞} (w : W1pWitness p f Ω)
    (v : W1pWitness q g Ω) (hΩ : IsOpen Ω) (hfg : f =ᵐ[volume.restrict Ω] g) :
    w.weakGrad =ᵐ[volume.restrict Ω] v.weakGrad :=
  (w.congr_ae hfg).weakGrad_ae_eq v hΩ

end W1pWitness

theorem memW1p_zero {p : ℝ≥0∞} (hp : 1 ≤ p) (Ω : Set E) :
    MemW1p p (fun _ : E => 0) Ω := (W1pWitness.zero hp Ω).memW1p

theorem MemW1p.add {p : ℝ≥0∞} {Ω : Set E} {f g : E → ℝ}
    (hf : MemW1p p f Ω) (hg : MemW1p p g Ω) : MemW1p p (f + g) Ω :=
  (hf.someWitness.add hg.someWitness).memW1p

theorem MemW1p.smul {p : ℝ≥0∞} {Ω : Set E} {f : E → ℝ}
    (hf : MemW1p p f Ω) (c : ℝ) : MemW1p p (fun x => c • f x) Ω :=
  (hf.someWitness.smul c).memW1p

theorem MemW1p.sub {p : ℝ≥0∞} {Ω : Set E} {f g : E → ℝ}
    (hf : MemW1p p f Ω) (hg : MemW1p p g Ω) : MemW1p p (f - g) Ω :=
  (hf.someWitness.sub hg.someWitness).memW1p

theorem MemW1p.neg {p : ℝ≥0∞} {Ω : Set E} {f : E → ℝ}
    (hf : MemW1p p f Ω) : MemW1p p (-f) Ω := hf.someWitness.neg.memW1p

theorem MemW1p.restrict {p : ℝ≥0∞} {Ω U : Set E} {f : E → ℝ}
    (hf : MemW1p p f Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω) : MemW1p p f U :=
  (hf.someWitness.restrict hU hUΩ).memW1p

theorem memW1p_congr_ae {p : ℝ≥0∞} {Ω : Set E} {f g : E → ℝ}
    (hfg : f =ᵐ[volume.restrict Ω] g) : MemW1p p f Ω ↔ MemW1p p g Ω :=
  ⟨fun hf => (hf.someWitness.congr_ae hfg).memW1p,
    fun hg => (hg.someWitness.congr_ae hfg.symm).memW1p⟩

end PDELib.FunctionSpaces.Sobolev
