import PDELibNextR19.Bubble.ClassicalFourierBounds
import Mathlib.Topology.TietzeExtension

/-!
# Actual continuous extension used only on a fixed closed physical disk

Original private PDELib R20 proofs by OpenAI Codex, 2026. Mathlib's proved
Tietze extension theorem supplies a continuous ambient representative. Equality
with the given function on the disk is proved; no extension is an assumption.
No differentiability or PDE outside the disk is asserted. Inherited PDELib and
Mathlib authorship retained. Private research use; no external publication.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR20.ContinuousDiskExtension

def restriction (ξ : ℂ) (R : ℝ) (u : ℂ → ℝ)
    (hu : ContinuousOn u (closedBall ξ R)) : C(closedBall ξ R,ℝ) where
  toFun x := u x
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp hu

theorem exists_extension (ξ : ℂ) (R : ℝ) (u : ℂ → ℝ)
    (hu : ContinuousOn u (closedBall ξ R)) :
    ∃v : C(ℂ,ℝ), ∀x∈closedBall ξ R, v x=u x := by
  obtain ⟨v,hv⟩ := (restriction ξ R u hu).exists_restrict_eq isClosed_closedBall
  refine ⟨v,fun x hx => ?_⟩
  exact congrArg (fun f : C(closedBall ξ R,ℝ) => f ⟨x,hx⟩) hv

def extension (ξ : ℂ) (R : ℝ) (u : ℂ → ℝ)
    (hu : ContinuousOn u (closedBall ξ R)) : C(ℂ,ℝ) :=
  Classical.choose (exists_extension ξ R u hu)

theorem extension_agrees (ξ : ℂ) (R : ℝ) (u : ℂ → ℝ)
    (hu : ContinuousOn u (closedBall ξ R)) {x : ℂ} (hx : x∈closedBall ξ R) :
    extension ξ R u hu x=u x :=
  Classical.choose_spec (exists_extension ξ R u hu) x hx

/-- Every actual angular coefficient within the physical disk is unchanged. -/
theorem coefficient_agrees {δ T t : ℝ} (hδ : 0<δ) (ξ : ℂ) (u : ℂ → ℝ)
    (hu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (b : Bool) (n : ℕ) (ht : t≤T) :
    PDELibNextR19.ClassicalFourier.coefficient δ ξ
      (extension ξ (δ*Real.exp T) u hu) b n t=
      PDELibNextR19.ClassicalFourier.coefficient δ ξ u b n t := by
  unfold PDELibNextR19.ClassicalFourier.coefficient
    PDELibNextR19.ClassicalFourierCalculus.average
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only [PDELibNextR13.PolarDifferential.pullback]
  rw [extension_agrees ξ (δ*Real.exp T) u hu
    (PDELibNextR19.ClassicalFourierBounds.point_mem_closedBall hδ ξ θ ht)]

/-- The physical source coefficient differs from the actual profile coefficient
by exactly the squared radius. -/
theorem angularSource_eq (δ : ℝ) (ξ : ℂ) (u : ℂ → ℝ) (b : Bool) (n : ℕ) (t : ℝ) :
    PDELibNextR8.FourierSource.angularSource δ ξ u
      (PDELibNextR19.ClassicalFourierCalculus.trig b n) t=
      (δ*Real.exp t)^2*PDELibNextR19.ClassicalFourier.coefficient δ ξ u b n t := by
  unfold PDELibNextR8.FourierSource.angularSource PDELibNextR19.ClassicalFourier.coefficient
    PDELibNextR19.ClassicalFourierCalculus.average PDELibNextR13.PolarDifferential.pullback
  simp only [PDELibNextR13.PolarDifferential.point_eq_circlePoint]
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Continuous ambient functions give continuous actual profile coefficients. -/
theorem coefficient_continuous {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) (b : Bool) (n : ℕ) :
    Continuous (PDELibNextR19.ClassicalFourier.coefficient δ ξ u b n) := by
  have E (t : ℝ) : PDELibNextR19.ClassicalFourier.coefficient δ ξ u b n t=
      PDELibNextR8.FourierSource.angularSource δ ξ u
        (PDELibNextR19.ClassicalFourierCalculus.trig b n) t/(δ*Real.exp t)^2 := by
    rw [angularSource_eq]
    field_simp
  simp_rw [funext E]
  apply Continuous.div
    (PDELibNextR8.FourierSource.angularSource_continuous δ ξ hu
      (PDELibNextR19.ClassicalFourierCalculus.trig_contDiff b n (m:=0)).continuous)
    ((continuous_const.mul Real.continuous_exp).pow 2)
  intro t
  exact pow_ne_zero 2 (mul_ne_zero hδ.ne' (Real.exp_ne_zero t))

/-- Original disk continuity suffices, including the actual outer endpoint. -/
theorem coefficient_continuousOn {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : ContinuousOn u (closedBall ξ (δ*Real.exp T))) (b : Bool) (n : ℕ) :
    ContinuousOn (PDELibNextR19.ClassicalFourier.coefficient δ ξ u b n) (Iic T) := by
  apply (coefficient_continuous hδ ξ (extension ξ (δ*Real.exp T) u hu).continuous b n).continuousOn.congr
  intro t ht
  exact (coefficient_agrees hδ ξ u hu b n ht).symm

end PDELibNextR20.ContinuousDiskExtension
