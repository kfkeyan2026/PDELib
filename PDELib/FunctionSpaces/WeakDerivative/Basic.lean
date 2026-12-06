module

/- Copyright (c) 2026 PDELib contributors. See the project LICENSE. -/

public import PDELib.FunctionSpaces.WeakDerivative.Algebra
public import PDELib.FunctionSpaces.WeakDerivative.TauCetiBridge

/-! # Weak partial derivatives with restricted-measure integrability

The Sobolev witness API uses local integrability for the restricted measure
at every point of the ambient space, including boundary points of the domain.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace PDELib.FunctionSpaces.WeakDerivative

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The coordinate derivative identity together with local integrability of both operands. -/
structure HasWeakPartial (i : Fin d) (g f : E → ℝ) (Ω : Set E) : Prop where
  function_locallyIntegrable : LocallyIntegrable f (volume.restrict Ω)
  derivative_locallyIntegrable : LocallyIntegrable g (volume.restrict Ω)
  identity : WeakPartialIdentity i g f Ω

/-- Two representatives of the same weak partial derivative agree almost everywhere on an open set. -/
theorem HasWeakPartial.ae_eq {i : Fin d} {f g₁ g₂ : E → ℝ} {Ω : Set E}
    (h₁ : HasWeakPartial i g₁ f Ω) (hΩ : IsOpen Ω) (h₂ : HasWeakPartial i g₂ f Ω) :
    g₁ =ᵐ[volume.restrict Ω] g₂ :=
  ae_eq_of_tauCeti_weakPartials hΩ h₁.identity h₂.identity
    (locallyIntegrableOn_of_locallyIntegrable_restrict h₁.function_locallyIntegrable)
    (locallyIntegrableOn_of_locallyIntegrable_restrict h₁.derivative_locallyIntegrable)
    (locallyIntegrableOn_of_locallyIntegrable_restrict h₂.derivative_locallyIntegrable)

/-- Weak partial derivatives add on the same domain. -/
theorem HasWeakPartial.add {i : Fin d} {f₁ f₂ g₁ g₂ : E → ℝ} {Ω : Set E}
    (h₁ : HasWeakPartial i g₁ f₁ Ω) (h₂ : HasWeakPartial i g₂ f₂ Ω) :
    HasWeakPartial i (g₁ + g₂) (f₁ + f₂) Ω where
  function_locallyIntegrable := h₁.function_locallyIntegrable.add h₂.function_locallyIntegrable
  derivative_locallyIntegrable := h₁.derivative_locallyIntegrable.add h₂.derivative_locallyIntegrable
  identity := h₁.identity.add h₂.identity h₁.function_locallyIntegrable h₂.function_locallyIntegrable
    h₁.derivative_locallyIntegrable h₂.derivative_locallyIntegrable

end PDELib.FunctionSpaces.WeakDerivative
