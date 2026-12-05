import PDELibNextR8.Bubble.LocalFourierSource
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Actual compactly supported weighted moments on a closed disk

Original private PDELib R17 implementation by OpenAI Codex. A proved Tietze
extension supplies a continuous representative, but the weighted density is
independent of that choice because its support lies in the disk. Linearity
is proved for that density, never assumed for the extension operator. All
integrals are genuinely integrable and the bound is the actual L1 weight mass.
Inherited authorship, attribution and personal research-use restrictions apply.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR17.MomentFunctionalBasic

/-- One actual continuous extension, used only inside the weighted support. -/
def extension (ξ : ℂ) (R : ℝ) (u : C(closedBall ξ R,ℝ)) : C(ℂ,ℝ) :=
  Classical.choose (u.exists_restrict_eq isClosed_closedBall)

theorem extension_restrict (ξ : ℂ) (R : ℝ) (u : C(closedBall ξ R,ℝ)) :
    (extension ξ R u).restrict (closedBall ξ R)=u :=
  Classical.choose_spec (u.exists_restrict_eq isClosed_closedBall)

theorem extension_on (ξ : ℂ) (R : ℝ) (u : C(closedBall ξ R,ℝ))
    {x : ℂ} (hx : x∈closedBall ξ R) : extension ξ R u x=u ⟨x,hx⟩ := by
  exact congrArg (fun g : C(closedBall ξ R,ℝ) => g ⟨x,hx⟩) (extension_restrict ξ R u)

/-- Values outside the closed disk disappear pointwise, before integration. -/
theorem density_eq (ξ : ℂ) (R : ℝ) {w : ℂ → ℝ}
    (hw : Function.support w⊆closedBall ξ R) (u : C(closedBall ξ R,ℝ))
    {v : ℂ → ℝ} (hv : ∀ (x : ℂ) (hx : x∈closedBall ξ R), v x=u ⟨x,hx⟩) :
    (fun x => w x*extension ξ R u x)=fun x => w x*v x := by
  funext x
  by_cases hx : x∈closedBall ξ R
  · rw [extension_on ξ R u hx,hv x hx]
  · have H : w x=0 := by
      by_contra H
      exact hx (hw H)
    simp [H]

theorem density_integrable (ξ : ℂ) (R : ℝ) {w : ℂ → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w) (u : C(closedBall ξ R,ℝ)) :
    Integrable (fun x => w x*extension ξ R u x) :=
  (hw.mul (extension ξ R u).continuous).integrable_of_hasCompactSupport hc.mul_right

def mass (w : ℂ → ℝ) : ℝ := ∫x : ℂ,|w x|

theorem mass_nonneg (w : ℂ → ℝ) : 0≤mass w := integral_nonneg fun x => abs_nonneg (w x)

theorem integral_bound (ξ : ℂ) (R : ℝ) {w : ℂ → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w)
    (hs : Function.support w⊆closedBall ξ R) (u : C(closedBall ξ R,ℝ)) :
    ‖∫x : ℂ,w x*extension ξ R u x‖≤mass w*‖u‖ := by
  have H : Integrable (fun x : ℂ => |w x| *‖u‖) :=
    (hw.integrable_of_hasCompactSupport hc).abs.mul_const ‖u‖
  calc
    _ ≤ ∫x : ℂ,|w x| *‖u‖ := norm_integral_le_of_norm_le H (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_mul]
      by_cases hx : x∈closedBall ξ R
      · rw [extension_on ξ R u hx]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm ⟨x,hx⟩) (abs_nonneg _)
      · have Z : w x=0 := by
          by_contra Z
          exact hx (hs Z)
        simp [Z])
    _ = _ := by rw [integral_mul_const];rfl

/-- A linear weighted integral obtained from the actual extension-independent density. -/
def linear (ξ : ℂ) (R : ℝ) {w : ℂ → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w)
    (hs : Function.support w⊆closedBall ξ R) : C(closedBall ξ R,ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∫x : ℂ,w x*extension ξ R u x
  map_add' u v := by
    have E := density_eq ξ R hs (u+v)
      (v:=fun x => extension ξ R u x+extension ξ R v x) (by
        intro x hx
        rw [extension_on ξ R u hx,extension_on ξ R v hx]
        rfl)
    rw [E]
    simp_rw [mul_add]
    exact integral_add (density_integrable ξ R hw hc u) (density_integrable ξ R hw hc v)
  map_smul' c u := by
    have E := density_eq ξ R hs (c • u)
      (v:=fun x => c*extension ξ R u x) (by
        intro x hx
        rw [extension_on ξ R u hx]
        rfl)
    rw [E]
    simp only [RingHom.id_apply,smul_eq_mul]
    simp_rw [show ∀x : ℂ,w x*(c*extension ξ R u x)=c*(w x*extension ξ R u x) by intro x;ring]
    exact integral_const_mul c _

/-- The actual weighted moment as a bounded linear functional. -/
def functional (ξ : ℂ) (R : ℝ) {w : ℂ → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w)
    (hs : Function.support w⊆closedBall ξ R) : C(closedBall ξ R,ℝ) →L[ℝ] ℝ :=
  (linear ξ R hw hc hs).mkContinuous (mass w) (integral_bound ξ R hw hc hs)

@[simp] theorem functional_apply (ξ : ℂ) (R : ℝ) {w : ℂ → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w)
    (hs : Function.support w⊆closedBall ξ R) (u : C(closedBall ξ R,ℝ)) :
    functional ξ R hw hc hs u=∫x : ℂ,w x*extension ξ R u x := rfl

theorem functional_norm (ξ : ℂ) (R : ℝ) {w : ℂ → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w)
    (hs : Function.support w⊆closedBall ξ R) : ‖functional ξ R hw hc hs‖≤mass w :=
  LinearMap.mkContinuous_norm_le _ (mass_nonneg w) _

/-- Recovery uses only values on the disk; the external function need not be
continuous outside it. Actual integrability is returned independently. -/
theorem functional_eq_integral (ξ : ℂ) (R : ℝ) {w : ℂ → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w)
    (hs : Function.support w⊆closedBall ξ R) (u : C(closedBall ξ R,ℝ))
    {v : ℂ → ℝ} (hv : ∀ (x : ℂ) (hx : x∈closedBall ξ R), v x=u ⟨x,hx⟩) :
    functional ξ R hw hc hs u=∫x : ℂ,w x*v x ∧ Integrable (fun x : ℂ => w x*v x) := by
  have E := density_eq ξ R hs u hv
  constructor
  · rw [functional_apply,E]
  · rw [←E]
    exact density_integrable ξ R hw hc u

end PDELibNextR17.MomentFunctionalBasic
