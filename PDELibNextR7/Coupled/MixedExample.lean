import PDELibNextR7.Coupled.WeightedCorrection
import PDELibNextR6.Nonlinear.SublinearExamples

/-! A nonzero asymmetric client for the new mixed correction theorem.
The exponents are (3/4,2), with product 3/2>1; both off-diagonal blocks are
nonzero and the residual varies with position. This is a genuine coupled
nonlinear equation in bounded continuous functions. It is deliberately not
labelled a concentrating elliptic PDE, since these particular blocks are
multiplication operators rather than the required differential inverse. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Real Set
namespace PDELibNextR7.Coupled.Examples
open PDELibNextR6.Nonlinear.Sublinear
open PDELibNextR6.Nonlinear.Sublinear.Examples

def forcing : Pair (ℝ × ℝ) :=
  ((1/16:ℝ) • oscillatoryResidual,(1/32:ℝ) • oscillatoryResidual)

theorem forcing_bound : ‖forcing.1‖≤(2:ℝ)*(1/64)/2 ∧ ‖forcing.2‖≤(1:ℝ)*(1/64)/2 := by
  constructor
  · change ‖(1/16:ℝ) • oscillatoryResidual‖≤_
    rw [norm_smul,Real.norm_eq_abs]
    norm_num
    linarith [oscillatoryResidual_norm]
  · change ‖(1/32:ℝ) • oscillatoryResidual‖≤_
    rw [norm_smul,Real.norm_eq_abs]
    norm_num
    linarith [oscillatoryResidual_norm]

/-- Unequal exponents and genuinely coupled, nonzero corrections. The physical
profiles vanish on the unit circle and remain nonnegative throughout the plane. -/
theorem asymmetric_correction :
    ∃ u w : Functions (ℝ × ℝ), ‖u‖≤1/32 ∧ ‖w‖≤1/64 ∧ 0<u (0,0) ∧
      (∀ x, u x=forcing.1 x+(w x)^2) ∧
      (∀ x, w x=forcing.2 x+2*remainder (3/4) (u x)) ∧
      (∀ x, diskWeight x/2≤diskWeight x+diskWeight x*u x) ∧
      (∀ x, (diskWeight x)^2/2≤(diskWeight x)^2+(diskWeight x)^2*w x) ∧
      (∀ x : ℝ × ℝ, x.1^2+x.2^2=1 →
        diskWeight x*u x=0 ∧ (diskWeight x)^2*w x=0) := by
  let I : Functions (ℝ × ℝ) →L[ℝ] Functions (ℝ × ℝ) := ContinuousLinearMap.id ℝ _
  have hrow : max (‖(0:Functions (ℝ × ℝ) →L[ℝ] Functions (ℝ × ℝ))‖+(1/2:ℝ)*‖I‖)
      ((2:ℝ)*‖(2:ℝ) • I‖+‖(0:Functions (ℝ × ℝ) →L[ℝ] Functions (ℝ × ℝ))‖)*
        max (2:ℝ) 1*(1/64:ℝ)≤1/4 := by
    have HI : ‖I‖≤1 := ContinuousLinearMap.norm_id_le
    have H2 := ContinuousLinearMap.opNorm_smul_le (2:ℝ) I
    norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at H2
    rw [ContinuousLinearMap.opNorm_zero]
    have HM : max ((0:ℝ)+1/2*‖I‖) (2*‖(2:ℝ) • I‖+0)≤4 := by
      apply max_le <;> linarith
    calc
      _ ≤ 4*max (2:ℝ) 1*(1/64:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨v,hv,E,_uniq⟩ := exists_unique_four_blocks (α:=ℝ × ℝ)
    (p:=(3/4:ℝ)) (a:=2) (b:=1) (θ:=(1/64:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    0 I ((2:ℝ) • I) 0 forcing (by simpa only [div_one] using hrow) forcing_bound.1 forcing_bound.2
  have P := correction_unscaled (p:=(3/4:ℝ)) (a:=2) (b:=1) (θ:=(1/64:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    0 I ((2:ℝ) • I) 0 forcing v hv E
  let u : Functions (ℝ × ℝ) := (2:ℝ) • v.1
  let w : Functions (ℝ × ℝ) := v.2
  have hu : ‖u‖≤1/32 := by
    dsimp [u];rw [norm_smul,Real.norm_eq_abs];norm_num
    linarith [(norm_fst_le v).trans hv]
  have hw : ‖w‖≤1/64 := (norm_snd_le v).trans hv
  have PU : ∀ x, u x=forcing.1 x+(w x)^2 := by
    intro x
    have H := congrArg (fun y : Pair (ℝ × ℝ) => y.1 x) P
    simpa [rescale,blocks_apply,I,squareMap_apply,u,w] using H
  have PW : ∀ x, w x=forcing.2 x+2*remainder (3/4) (u x) := by
    intro x
    have H := congrArg (fun y : Pair (ℝ × ℝ) => y.2 x) P
    simpa [rescale,blocks_apply,I,u,w] using H
  refine ⟨u,w,hu,hw,?_,PU,PW,?_,?_,?_⟩
  · have H := PU (0,0)
    have R : forcing.1 (0,0)=(1/256:ℝ) := by norm_num [forcing,oscillatoryResidual_apply]
    rw [R] at H
    nlinarith [sq_nonneg (w (0,0))]
  · intro x
    exact relative_profile_lower (diskWeight_nonneg x) ((u.norm_coe_le_norm x).trans (by linarith : ‖u‖≤1/2))
  · intro x
    exact relative_profile_lower (sq_nonneg _) ((w.norm_coe_le_norm x).trans (by linarith : ‖w‖≤1/2))
  · intro x hx
    simp [diskWeight_boundary hx]

/-- The example belongs to the genuinely mixed superlinear-product range. -/
theorem asymmetric_exponents : (0:ℝ)<3/4 ∧ (3/4:ℝ)<1 ∧ (1:ℝ)<(3/4)*2 := by norm_num

end PDELibNextR7.Coupled.Examples
