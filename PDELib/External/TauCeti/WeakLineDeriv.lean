/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Weak directional derivatives and their almost-everywhere uniqueness, selected from
TauCeti/Analysis/Sobolev/WeakDeriv/Basic.lean at 2fd255d997f47c0b5d834ee416c7015d55444ce5.
PDELib places the selected declarations in its external namespace and imports their Mathlib
dependencies directly. See licenses/TauCeti-LICENSE. -/

public section
namespace PDELib.External.TauCeti
open MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {v : E}

section Defs
variable [MeasurableSpace E] {μ : Measure E} {u u' : E → F}

/-- A weak directional derivative tested against compactly supported smooth functions. -/
def HasWeakLineDerivOn (μ : Measure E) (Ω : Opens E) (u u' : E → F) (v : E) : Prop :=
  CompleteSpace F ∧ LocallyIntegrableOn u Ω μ ∧ LocallyIntegrableOn u' Ω μ ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u x ∂μ = -∫ x, (φ : E → ℝ) x • u' x ∂μ

/-- The constructor-and-eliminator form of `HasWeakLineDerivOn`, using bundled test functions.
The definition is sealed by the module system, so downstream modules use this theorem rather than
unfolding it. -/
theorem hasWeakLineDerivOn_iff_testFunction :
    HasWeakLineDerivOn μ Ω u u' v ↔
      CompleteSpace F ∧ LocallyIntegrableOn u Ω μ ∧ LocallyIntegrableOn u' Ω μ ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u x ∂μ =
            -∫ x, (φ : E → ℝ) x • u' x ∂μ :=
  Iff.rfl

/-- The codomain of a weak derivative is complete; use as `have := h.completeSpace`. -/
theorem HasWeakLineDerivOn.completeSpace (h : HasWeakLineDerivOn μ Ω u u' v) :
    CompleteSpace F := h.1

/-- A function that has a weak derivative on `Ω` is locally integrable on `Ω`. -/
theorem HasWeakLineDerivOn.locallyIntegrableOn (h : HasWeakLineDerivOn μ Ω u u' v) :
    LocallyIntegrableOn u Ω μ := h.2.1

/-- A weak derivative on `Ω` is locally integrable on `Ω`. -/
theorem HasWeakLineDerivOn.locallyIntegrableOn_deriv (h : HasWeakLineDerivOn μ Ω u u' v) :
    LocallyIntegrableOn u' Ω μ := h.2.2.1

/-- The integration-by-parts identity defining a weak derivative. -/
theorem HasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul
    (h : HasWeakLineDerivOn μ Ω u u' v) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u x ∂μ = -∫ x, (φ : E → ℝ) x • u' x ∂μ := h.2.2.2 φ

end Defs

section Integrability

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {u u' : E → F}

/-- A test function on `Ω` scales a function locally integrable on `Ω` to a globally integrable
one: this is `TestFunction.integrable_bilin` for scalar multiplication. -/
theorem integrable_smul_of_locallyIntegrableOn {w : E → F} (hw : LocallyIntegrableOn w Ω μ)
    (φ : 𝓓(Ω, ℝ)) : Integrable (fun x => (φ : E → ℝ) x • w x) μ := by
  simpa using TestFunction.integrable_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hw φ
end Integrability

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} {u : E → F}

/-- **A weak derivative is unique almost everywhere.** Two weak derivatives of `u` in the same
direction on `Ω` agree almost everywhere on `Ω`.

This is the fundamental lemma of the calculus of variations: their difference integrates to zero
against every test function supported in `Ω`, and both are locally integrable on `Ω` because that
is part of `TauCeti.HasWeakLineDerivOn`. Completeness of `F`, which that lemma needs, comes from
`h₁` for the same reason. -/
theorem HasWeakLineDerivOn.ae_eq {u₁' u₂' : E → F} (h₁ : HasWeakLineDerivOn μ Ω u u₁' v)
    (h₂ : HasWeakLineDerivOn μ Ω u u₂' v) : u₁' =ᵐ[μ.restrict Ω] u₂' := by
  have := h₁.completeSpace
  have hu₁ := h₁.locallyIntegrableOn_deriv
  have hu₂ := h₂.locallyIntegrableOn_deriv
  have key : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ (Ω : Set E) →
      ∫ x, φ x • (u₁' - u₂') x ∂μ = 0 := by
    intro φ hφ hφc hφs
    have hi₁ : Integrable (fun x => φ x • u₁' x) μ := by
      simpa using integrable_smul_of_locallyIntegrableOn hu₁ (⟨φ, hφ, hφc, hφs⟩ : 𝓓(Ω, ℝ))
    have hi₂ : Integrable (fun x => φ x • u₂' x) μ := by
      simpa using integrable_smul_of_locallyIntegrableOn hu₂ (⟨φ, hφ, hφc, hφs⟩ : 𝓓(Ω, ℝ))
    have hsame : ∫ x, φ x • u₁' x ∂μ = ∫ x, φ x • u₂' x ∂μ := by
      have hneg := (h₁.integral_lineDeriv_smul_eq_neg_integral_smul ⟨φ, hφ, hφc, hφs⟩).symm.trans
        (h₂.integral_lineDeriv_smul_eq_neg_integral_smul ⟨φ, hφ, hφc, hφs⟩)
      simpa using neg_injective hneg
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub hi₁ hi₂, hsame, sub_self]
  have hzero := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hu₁.sub hu₂) key
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [hzero] with x hx hxΩ
  simpa [sub_eq_zero] using hx hxΩ

end PDELib.External.TauCeti
