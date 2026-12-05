module

/- PDELib contributors adapted Sobolev weak-derivative material from the
DeGiorgi project (Scott Armstrong, Julia Kempe and contributors), through
DifferentialGeometry. This file develops a domain-local weak derivative and
relates it to the ambient-domain definition. Upstream portions retain Apache-2.0. -/

public import PDELib.FunctionSpaces.Sobolev.Basic

/-! Domain-local weak derivatives.

`HasWeakPartialOn` asks for integrability near points *inside* the domain.
The earlier `WeakDerivative.HasWeakPartial` asks for local integrability of
the restricted measure at every ambient point, including boundary points.
We prove only the valid direction from that stronger condition to this one.
Sobolev `Lᵖ` witnesses supply the stronger condition when `1 ≤ p`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace PDELib.FunctionSpaces.Sobolev
open PDELib.FunctionSpaces.WeakDerivative

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A distributional partial derivative with integrability local to the domain. -/
structure HasWeakPartialOn (i : Fin d) (g f : E → ℝ) (Ω : Set E) : Prop where
  function_locallyIntegrableOn : LocallyIntegrableOn f Ω volume
  derivative_locallyIntegrableOn : LocallyIntegrableOn g Ω volume
  identity : WeakPartialIdentity i g f Ω

theorem hasWeakPartialOn_of_hasWeakPartial {i : Fin d} {g f : E → ℝ} {Ω : Set E}
    (h : HasWeakPartial i g f Ω) : HasWeakPartialOn i g f Ω :=
  ⟨locallyIntegrableOn_of_locallyIntegrable_restrict h.function_locallyIntegrable,
    locallyIntegrableOn_of_locallyIntegrable_restrict h.derivative_locallyIntegrable, h.identity⟩

theorem W1pWitness.hasWeakPartialOn {p : ENNReal} {f : E → ℝ} {Ω : Set E}
    (w : W1pWitness p f Ω) (i : Fin d) : HasWeakPartialOn i (fun x => w.weakGrad x i) f Ω :=
  hasWeakPartialOn_of_hasWeakPartial (w.hasWeakPartial i)

theorem HasWeakPartialOn.restrict {i : Fin d} {g f : E → ℝ} {Ω U : Set E}
    (h : HasWeakPartialOn i g f Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω) :
    HasWeakPartialOn i g f U :=
  ⟨h.function_locallyIntegrableOn.mono_set hUΩ,
    h.derivative_locallyIntegrableOn.mono_set hUΩ, h.identity.restrict hU hUΩ⟩

theorem HasWeakPartialOn.congr_ae {i : Fin d} {g f g' f' : E → ℝ} {Ω : Set E}
    (h : HasWeakPartialOn i g f Ω)
    (hf : f =ᵐ[volume.restrict Ω] f') (hg : g =ᵐ[volume.restrict Ω] g') :
    HasWeakPartialOn i g' f' Ω :=
  ⟨h.function_locallyIntegrableOn.congr hf, h.derivative_locallyIntegrableOn.congr hg,
    h.identity.congr_ae hf hg⟩

private theorem integrable_mul_test {g φ : E → ℝ} {Ω : Set E}
    (hg : LocallyIntegrableOn g Ω volume) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    Integrable (fun x => g x * φ x) volume := by
  have hint : IntegrableOn (fun x => g x * φ x) (tsupport φ) volume :=
    (hg.integrableOn_compact_subset hs hc).mul_continuousOn hφ.continuousOn hc
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp hint
  intro x hx
  apply subset_tsupport φ
  intro hzero
  exact hx (by simp [hzero])

/-- Uniqueness for genuine domain-local weak derivatives; no boundary
integrability is needed. -/
theorem HasWeakPartialOn.ae_eq {i : Fin d} {g₁ g₂ f : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (h₁ : HasWeakPartialOn i g₁ f Ω)
    (h₂ : HasWeakPartialOn i g₂ f Ω) : g₁ =ᵐ[volume.restrict Ω] g₂ := by
  have hzero : ∀ᵐ x ∂volume, x ∈ Ω → (g₁ - g₂) x = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (h₁.derivative_locallyIntegrableOn.sub h₂.derivative_locallyIntegrableOn)
    intro φ hφ hc hs
    have hi₁ := integrable_mul_test h₁.derivative_locallyIntegrableOn hφ.continuous hc hs
    have hi₂ := integrable_mul_test h₂.derivative_locallyIntegrableOn hφ.continuous hc hs
    have hv₁ : ∀ x, x ∉ Ω → g₁ x * φ x = 0 := by
      intro x hx
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]
    have hv₂ : ∀ x, x ∉ Ω → g₂ x * φ x = 0 := by
      intro x hx
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]
    have heq : (∫ x, g₁ x * φ x) = ∫ x, g₂ x * φ x := by
      have ha := h₁.identity φ hφ hc hs
      have hb := h₂.identity φ hφ hc hs
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hv₁] at ha
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hv₂] at hb
      linarith
    have hfun : (fun x => φ x • (g₁ - g₂) x) =
        (fun x => g₁ x * φ x - g₂ x * φ x) := by
      funext x
      simp only [Pi.sub_apply, smul_eq_mul]
      ring
    rw [hfun, integral_sub hi₁ hi₂, heq, sub_self]
  rw [← ae_restrict_iff' hΩ.measurableSet] at hzero
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

end PDELib.FunctionSpaces.Sobolev
