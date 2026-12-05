import PDELibNextR25.Bubble.DomainPoissonOperator
import PDELibNextR20.Bubble.PhysicalMomentBase

/-!
# Actual bounded local integral moments on the physical domain

Original private PDELib R28 proofs by OpenAI Codex (contributor bubble_moments_r28).
The integral uses the accepted R25 compact continuous extension, but locality
proves that the resulting functional is independent of all off-domain values.
Its linearity is proved; no linearity of the chosen Tietze extension is assumed.
Retain inherited PDELib and Mathlib authorship and private research use notices.
No external publication or transmission.
-/
noncomputable section
open Set MeasureTheory
namespace PDELibNextR28.BubbleMomentFunctional
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainContinuousExtension

def integral (D : Domain) (ψ : ℂ → ℝ) (u : C(closure D.region,ℝ)) : ℝ :=
  ∫ x, ψ x * extend D u x

theorem integrable (D : Domain) {ψ : ℂ → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (u : C(closure D.region,ℝ)) :
    Integrable (fun x => ψ x * extend D u x) :=
  PDELibNextR20.PhysicalMomentBase.product_integrable hψ hc (extend D u).continuous

theorem eq_ambient (D : Domain) {ψ : ℂ → ℝ}
    (hl : ∀ x, x ∉ closure D.region → ψ x = 0)
    (u : C(closure D.region,ℝ)) (v : ℂ → ℝ)
    (hv : ∀ x : closure D.region, v x = u x) :
    integral D ψ u = ∫ x, ψ x * v x := by
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ closure D.region
  · rw [show extend D u x = u ⟨x,hx⟩ from extend_apply D u ⟨x,hx⟩,
      hv ⟨x,hx⟩]
  · simp only [hl x hx,zero_mul]

theorem integral_add (D : Domain) {ψ : ℂ → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ)
    (hl : ∀ x, x ∉ closure D.region → ψ x = 0)
    (u v : C(closure D.region,ℝ)) :
    integral D ψ (u+v) = integral D ψ u + integral D ψ v := by
  rw [eq_ambient D hl (u+v) (fun x => extend D u x+extend D v x)
    (fun x => by simp only [extend_apply,ContinuousMap.add_apply])]
  simp_rw [mul_add]
  exact MeasureTheory.integral_add (integrable D hψ hc u) (integrable D hψ hc v)

theorem integral_smul (D : Domain) {ψ : ℂ → ℝ}
    (hl : ∀ x, x ∉ closure D.region → ψ x = 0)
    (c : ℝ) (u : C(closure D.region,ℝ)) :
    integral D ψ (c • u) = c * integral D ψ u := by
  rw [eq_ambient D hl (c • u) (fun x => c * extend D u x)
    (fun x => by simp only [extend_apply,ContinuousMap.smul_apply,smul_eq_mul])]
  simp_rw [show ∀ x, ψ x * (c * extend D u x) = c * (ψ x * extend D u x) by
    intro x; ring]
  exact MeasureTheory.integral_const_mul c _

theorem norm_integral_le (D : Domain) {ψ : ℂ → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (u : C(closure D.region,ℝ)) :
    ‖integral D ψ u‖ ≤ (∫ x, ‖ψ x‖) * ‖u‖ := by
  have hi : Integrable ψ := hψ.integrable_of_hasCompactSupport hc
  calc
    ‖integral D ψ u‖ ≤ ∫ x, ‖ψ x‖ * ‖u‖ := by
      apply norm_integral_le_of_norm_le (hi.norm.mul_const ‖u‖)
      filter_upwards [] with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (extend_norm_le D u x) (norm_nonneg _)
    _ = (∫ x, ‖ψ x‖) * ‖u‖ := MeasureTheory.integral_mul_const _ _

/-- A genuine bounded functional on the original closure, with actual integral values. -/
def functional (D : Domain) {ψ : ℂ → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ)
    (hl : ∀ x, x ∉ closure D.region → ψ x = 0) :
    C(closure D.region,ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := integral D ψ
      map_add' := integral_add D hψ hc hl
      map_smul' := fun c u => integral_smul D hl c u }
    (∫ x, ‖ψ x‖) (norm_integral_le D hψ hc)

@[simp] theorem functional_apply (D : Domain) {ψ : ℂ → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ)
    (hl : ∀ x, x ∉ closure D.region → ψ x = 0) (u : C(closure D.region,ℝ)) :
    functional D hψ hc hl u = integral D ψ u := rfl

end PDELibNextR28.BubbleMomentFunctional
