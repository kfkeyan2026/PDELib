import PDELibNextR20.Bubble.ContinuousDiskExtension
import PDELibNextR15.Bubble.WeakRemovableBasic

/-!
# Actual adjoint acting on separated compact annular tests

Original private PDELib R21 proofs by OpenAI Codex, 2026. The exact physical
adjoint pullback is derived from actual Fréchet/one-dimensional derivatives.
It is applied to the constructed annular test in WeakFourierEquation; no PDE
or mode equation is assumed here. Reuses R13 and Mathlib calculus, retaining
inherited authorship and personal-research-only notices.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace PDELibNextR21.WeakFourierTest
open PDELibNextR13.PolarDifferential
open PDELibNextR19.ClassicalFourierCalculus
open PDELibNextR12.GeneralWeakTest
open PDELibBubble.Jacobi (p cz)

def radialAdjoint (n : ℕ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv η) t+(2*p t-(n:ℝ)^2)*η t

theorem radialAdjoint_continuous (n : ℕ) {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) :
    Continuous (radialAdjoint n η) := by
  have C : ContDiff ℝ 1 (deriv η) := hη.deriv'
  have cp : Continuous p := by unfold p;exact continuous_const.sub (cz.pow 2)
  exact (C.continuous_deriv (by norm_num)).add
    (((continuous_const.mul cp).sub continuous_const).mul hη.continuous)

theorem radialAdjoint_compact (n : ℕ) {η : ℝ → ℝ} (hη : HasCompactSupport η) :
    HasCompactSupport (radialAdjoint n η) := hη.deriv.deriv.add hη.mul_left

theorem radialAdjoint_support (n : ℕ) (η : ℝ → ℝ) :
    tsupport (radialAdjoint n η) ⊆ tsupport η := by
  apply closure_minimal _ (isClosed_tsupport η)
  intro t ht
  by_contra H
  have H₁ := image_eq_zero_of_notMem_tsupport H
  have H₂ := image_eq_zero_of_notMem_tsupport
    (fun h => H (tsupport_deriv_subset (tsupport_deriv_subset h)))
  exact ht (by simp [radialAdjoint,H₁,H₂])

theorem trig_periodic (b : Bool) (n : ℕ) :
    Function.Periodic (trig b n) (2*Real.pi) := by
  intro θ
  cases b <;> simp only [trig,Bool.false_eq_true,ite_false,ite_true]
  · rw [mul_add]
    exact Real.sin_add_nat_mul_two_pi ((n:ℝ)*θ) n
  · rw [mul_add]
    exact Real.cos_add_nat_mul_two_pi ((n:ℝ)*θ) n

/-- The two genuine coordinate second derivatives give the radial adjoint. -/
theorem tensor_adjoint {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η)
    (b : Bool) (n : ℕ) (t θ : ℝ) :
    PDELibNextR12.GeneralWeakTest.test (fun z : ℝ×ℝ => η z.1*trig b n z.2) (t,θ)=
      radialAdjoint n η t*trig b n θ := by
  have hΦ : ContDiff ℝ 2 (fun z : ℝ×ℝ => η z.1*trig b n z.2) :=
    (hη.comp contDiff_fst).mul ((trig_contDiff b n).comp contDiff_snd)
  have D : deriv (trig b n)=trigD b n := funext fun s => (trig_hasDerivAt b n s).deriv
  have DD : deriv (deriv (trig b n)) θ= -((n:ℝ)^2)*trig b n θ := by
    rw [D]
    exact (trigD_hasDerivAt b n θ).deriv
  rw [PDELibNextR12.GeneralWeakTest.test,second_true hΦ,second_false hΦ]
  simp only [deriv_mul_const_field',deriv_const_mul_field',deriv_mul_const_field,
    deriv_const_mul_field]
  rw [DD]
  unfold radialAdjoint
  ring

/-- Pullback of the actual physical adjoint, using the proved polar formula. -/
theorem physical_adjoint {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {φ : ℂ → ℝ} {η : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hη : ContDiff ℝ 2 η)
    (b : Bool) (n : ℕ)
    (hpull : ∀t θ, φ (point δ ξ t θ)=η t*trig b n θ) (t θ : ℝ) :
    (δ*Real.exp t)^2 * PDELibNextR15.WeakRemovableBasic.adjoint
      (fun x => Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)) φ
      (point δ ξ t θ)=radialAdjoint n η t*trig b n θ := by
  have E : pullback δ ξ φ=fun z : ℝ×ℝ => η z.1*trig b n z.2 :=
    funext fun z => hpull z.1 z.2
  unfold PDELibNextR15.WeakRemovableBasic.adjoint
  rw [←physical_adjoint_pullback hδ ξ hφ,E]
  exact tensor_adjoint hη b n t θ

end PDELibNextR21.WeakFourierTest
