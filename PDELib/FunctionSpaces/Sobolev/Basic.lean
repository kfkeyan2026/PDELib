module

public import PDELib.FunctionSpaces.Sobolev.Definitions

/-! Integrability and uniqueness for first-order Sobolev witnesses.
Restricted-measure local integrability is derived from actual `Lᵖ` membership,
not supplied as a conclusion-shaped premise. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PDELib.FunctionSpaces.Sobolev
open PDELib.FunctionSpaces.WeakDerivative

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

namespace W1pWitness
variable {p : ℝ≥0∞} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))}

theorem function_locallyIntegrable (w : W1pWitness p f Ω) :
    LocallyIntegrable f (volume.restrict Ω) :=
  w.memLp.locallyIntegrable w.one_le

theorem partial_locallyIntegrable (w : W1pWitness p f Ω) (i : Fin d) :
    LocallyIntegrable (fun x => w.weakGrad x i) (volume.restrict Ω) :=
  (w.weakGrad_component_memLp i).locallyIntegrable w.one_le

/-- Bridge to the existing weak-derivative interface, including integrability. -/
theorem hasWeakPartial (w : W1pWitness p f Ω) (i : Fin d) :
    HasWeakPartial i (fun x => w.weakGrad x i) f Ω :=
  ⟨w.function_locallyIntegrable, w.partial_locallyIntegrable i, w.isWeakGrad i⟩

theorem weakGrad_memLp (w : W1pWitness p f Ω) :
    MemLp w.weakGrad p (volume.restrict Ω) := by
  apply MemLp.of_eval_piLp
  exact w.weakGrad_component_memLp

theorem weakGrad_norm_memLp (w : W1pWitness p f Ω) :
    MemLp (fun x => ‖w.weakGrad x‖) p (volume.restrict Ω) :=
  w.weakGrad_memLp.norm

theorem partial_ae_eq {q : ℝ≥0∞} (w : W1pWitness p f Ω)
    (v : W1pWitness q f Ω) (hΩ : IsOpen Ω) (i : Fin d) :
    (fun x => w.weakGrad x i) =ᵐ[volume.restrict Ω] (fun x => v.weakGrad x i) :=
  (w.hasWeakPartial i).ae_eq hΩ (v.hasWeakPartial i)

/-- A weak gradient is independent of witness and even of the chosen admissible exponent. -/
theorem weakGrad_ae_eq {q : ℝ≥0∞} (w : W1pWitness p f Ω)
    (v : W1pWitness q f Ω) (hΩ : IsOpen Ω) :
    w.weakGrad =ᵐ[volume.restrict Ω] v.weakGrad := by
  have h := ae_all_iff.mpr (fun i => w.partial_ae_eq v hΩ i)
  filter_upwards [h] with x hx
  ext i
  exact hx i

end W1pWitness

theorem MemW1p.one_le {p : ℝ≥0∞} {f : E → ℝ} {Ω : Set E}
    (hf : MemW1p p f Ω) : 1 ≤ p := hf.someWitness.one_le

theorem MemW1p.memLp {p : ℝ≥0∞} {f : E → ℝ} {Ω : Set E}
    (hf : MemW1p p f Ω) : MemLp f p (volume.restrict Ω) := hf.someWitness.memLp

theorem MemW1p.locallyIntegrable {p : ℝ≥0∞} {f : E → ℝ} {Ω : Set E}
    (hf : MemW1p p f Ω) : LocallyIntegrable f (volume.restrict Ω) :=
  hf.someWitness.function_locallyIntegrable

end PDELib.FunctionSpaces.Sobolev
