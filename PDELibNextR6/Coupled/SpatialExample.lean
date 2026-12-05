import PDELibNextR6.Coupled.Dirichlet
import PDELib.FunctionSpaces.Sobolev.NonzeroTest
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Private PDELib R6 regression instance: nonconstant spatial coupling on
an actual three-dimensional ball. The coefficient amplitude is unrestricted.
The nonzero load is obtained from a compactly supported smooth test, whose
existence and L² nonvanishing are already proved in PDELib.NonzeroTest. -/
noncomputable section
open Set MeasureTheory Metric
open scoped InnerProductSpace
namespace PDELibNextR6.Coupled.Dirichlet
open PDELib.FunctionSpaces.Sobolev DirichletGradient
open PDELib.External.OpenAI.Analysis.PDE.Weak
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The physical quadratic form has positive and negative full H¹₀ directions. -/
def energyForm (hΩ : IsOpen Ω) (M : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    (u v : H10 hΩ) : ℝ :=
  ‖gradient hΩ u‖^2 + 2*inner ℝ (M (H10.toL2 hΩ u)) (H10.toL2 hΩ v) - ‖gradient hΩ v‖^2

theorem energyForm_signs (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) (M : DomainL2 Ω →L[ℝ] DomainL2 Ω) {w : H10 hΩ} (hw : w≠0) :
    0 < energyForm hΩ M w 0 ∧ energyForm hΩ M 0 w < 0 := by
  have hn : 0 < ‖gradient hΩ w‖ := by
    change 0 < ‖equiv hΩ hb hd w‖
    apply norm_pos_iff.mpr
    intro he
    apply hw
    exact (equiv hΩ hb hd).injective (he.trans (equiv hΩ hb hd).map_zero.symm)
  simp only [energyForm,map_zero,inner_zero_right,inner_zero_left,norm_zero,
    mul_zero,add_zero]
  constructor <;> nlinarith

/-- Nonempty domains supply a nonzero load and a nonzero solution pair.
This eliminates the zero-space and zero-forcing cases as the only regressions. -/
theorem exists_nontrivial (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) (hne : Ω.Nonempty) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (hc : Continuous c) {B : ℝ} (hB : ∀ x, |c x| ≤ B) :
    ∃ (f : DomainL2 Ω) (u v : H10 hΩ), f≠0 ∧
      WeakSystem hΩ (cutoffL2 c hc hB) f 0 u v ∧ (u≠0 ∨ v≠0) ∧
      ‖gradient hΩ u‖ + ‖gradient hΩ v‖ ≤ 2 * ‖inclusion hΩ hb hd‖ * ‖f‖ := by
  obtain ⟨w,hw⟩ := H10.exists_toL2_ne_zero hΩ hne
  obtain ⟨u,v,hs,_,hbnd⟩ := exists_coefficient hΩ hb hd c hc hB (H10.toL2 hΩ w) 0
  refine ⟨H10.toL2 hΩ w,u,v,hw,hs,?_,by simpa using hbnd⟩
  by_contra hzero
  push Not at hzero
  have he := hs.1 w
  simp only [hzero.1,hzero.2,map_zero,inner_zero_left,add_zero,real_inner_self_eq_norm_sq] at he
  apply hw
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (H10.toL2 hΩ w)]

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
def ball3 : Set Space3 := ball 0 1

def sineCoupling (τ : ℝ) (x : Space3) : ℝ := τ * Real.sin (x 0)

theorem sineCoupling_continuous (τ : ℝ) : Continuous (sineCoupling τ) :=
  continuous_const.mul (Real.continuous_sin.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))

theorem sineCoupling_bound (τ : ℝ) (x : Space3) : |sineCoupling τ x| ≤ |τ| := by
  rw [sineCoupling,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg τ) (Real.abs_sin_le_one _)

/-- The coefficient is nonconstant on the chosen physical domain for τ≠0. -/
theorem sineCoupling_nonconstant {τ : ℝ} (hτ : τ≠0) :
    ∃ x ∈ ball3, ∃ y ∈ ball3, sineCoupling τ x ≠ sineCoupling τ y := by
  let y : Space3 := EuclideanSpace.single 0 (1/2 : ℝ)
  refine ⟨0,by simp [ball3],y,?_,?_⟩
  · norm_num [ball3,y,mem_ball,dist_zero_right]
  · have hp : 0 < Real.sin (1/2 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    simpa [sineCoupling,y] using (mul_ne_zero hτ (ne_of_gt hp)).symm

/-- Every real coupling amplitude, with no smallness restriction, has a
nontrivial Dirichlet solution with an amplitude-independent energy estimate. -/
theorem ball3_unrestricted_amplitude (τ : ℝ) :
    ∃ (f : DomainL2 ball3) (u v : H10 (show IsOpen ball3 from isOpen_ball)), f≠0 ∧
      WeakSystem isOpen_ball (cutoffL2 (sineCoupling τ) (sineCoupling_continuous τ)
        (sineCoupling_bound τ)) f 0 u v ∧ (u≠0 ∨ v≠0) ∧
      ‖gradient isOpen_ball u‖ + ‖gradient isOpen_ball v‖ ≤
        2 * ‖inclusion isOpen_ball (isBounded_ball : Bornology.IsBounded ball3)
          (by norm_num : 2 < (3:ℝ))‖ * ‖f‖ := by
  exact exists_nontrivial isOpen_ball isBounded_ball (by norm_num)
    ⟨0,by simp⟩ _ (sineCoupling_continuous τ) (sineCoupling_bound τ)

end PDELibNextR6.Coupled.Dirichlet
