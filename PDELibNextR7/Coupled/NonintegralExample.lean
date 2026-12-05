import PDELibNextR7.Coupled.TwoPowerCorrection
import PDELibNextR6.Nonlinear.SublinearExamples

/-! Original private PDELib R7 mathematical client. Both exponents are
nonintegral: `(p,q)=(3/4,3/2)`, with `p*q=9/8>1`. The row criterion is
verified for the nonzero coupled blocks `(0,I;2I,0)`. Both corrections are
strictly positive at the center, and their physical realizations vanish on
the disk boundary. This tests the functional correction chain, not an
unproved assertion about an elliptic concentrating inverse. -/
noncomputable section
open Real Set
namespace PDELibNextR7.Coupled.Nonintegral
open PDELibNextR6.Nonlinear.Sublinear
open PDELibNextR6.Nonlinear.Sublinear.Examples

/-- An explicit positive radius with no unverified numerical power estimates. -/
def radius (q : ℝ) : ℝ := 1/(1024*(1+powerConstant q))

theorem radius_pos (q : ℝ) : 0<radius q := by
  unfold radius
  exact one_div_pos.mpr (mul_pos (by norm_num) (by linarith [powerConstant_nonneg q]))

theorem radius_identity (q : ℝ) : radius q*(1+powerConstant q)=1/1024 := by
  have H : 1+powerConstant q≠0 := by linarith [powerConstant_nonneg q]
  unfold radius
  field_simp

theorem radius_bound (q : ℝ) : radius q≤1/1024 := by
  nlinarith [radius_identity q,radius_pos q,powerConstant_nonneg q]

theorem constant_radius_bound (q : ℝ) : powerConstant q*radius q≤1/1024 := by
  nlinarith [radius_identity q,radius_pos q]

theorem nonlinear_radius_bound (q : ℝ) : twoPowerConstant q 2 1*radius q≤2/1024 := by
  unfold twoPowerConstant
  rw [one_mul,max_mul_of_nonneg _ _ (radius_pos q).le]
  apply max_le
  · linarith [radius_bound q]
  · linarith [constant_radius_bound q]

def forcing (q : ℝ) : Pair (ℝ × ℝ) :=
  (radius q • oscillatoryResidual,(radius q/2) • oscillatoryResidual)

theorem forcing_bound (q : ℝ) : ‖(forcing q).1‖≤2*radius q/2 ∧ ‖(forcing q).2‖≤radius q/2 := by
  have H := oscillatoryResidual_norm
  have P := (radius_pos q).le
  constructor
  · change ‖radius q • oscillatoryResidual‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (radius_pos q)]
    nlinarith
  · change ‖(radius q/2) • oscillatoryResidual‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (radius_pos q) (by norm_num) : 0<radius q/2)]
    nlinarith

theorem nonintegral_correction :
    ∃ u w : Functions (ℝ × ℝ), ‖u‖≤2*radius (3/2) ∧ ‖w‖≤radius (3/2) ∧
      0<u (0,0) ∧ 0<w (0,0) ∧
      (∀ x, u x=(forcing (3/2)).1 x+remainder (3/2) (w x)) ∧
      (∀ x, w x=(forcing (3/2)).2 x+2*remainder (3/4) (u x)) ∧
      (∀ x : ℝ × ℝ, x.1^2+x.2^2=1 →
        diskWeight x*u x=0 ∧ (diskWeight x)^2*w x=0) := by
  let θ := radius (3/2)
  have hθ : 0<θ := radius_pos _
  have hsmall : θ≤1/1024 := radius_bound _
  let I : Functions (ℝ × ℝ) →L[ℝ] Functions (ℝ × ℝ) := ContinuousLinearMap.id ℝ _
  have hrow : max (‖(0:Functions (ℝ × ℝ) →L[ℝ] Functions (ℝ × ℝ))‖+(1/2:ℝ)*‖I‖)
      ((2:ℝ)*‖(2:ℝ) • I‖+‖(0:Functions (ℝ × ℝ) →L[ℝ] Functions (ℝ × ℝ))‖)*
        twoPowerConstant (3/2) 2 1*θ≤1/2 := by
    have HI : ‖I‖≤1 := ContinuousLinearMap.norm_id_le
    have H2 := ContinuousLinearMap.opNorm_smul_le (2:ℝ) I
    norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at H2
    rw [ContinuousLinearMap.opNorm_zero]
    have HM : max ((0:ℝ)+1/2*‖I‖) (2*‖(2:ℝ) • I‖+0)≤4 := by
      apply max_le <;> linarith
    calc
      _ ≤ 4*twoPowerConstant (3/2) 2 1*θ := by
        apply mul_le_mul_of_nonneg_right _ hθ.le
        exact mul_le_mul_of_nonneg_right HM (twoPowerConstant_nonneg _ (by norm_num))
      _ ≤ _ := by linarith [nonlinear_radius_bound (3/2)]
  obtain ⟨v,hv,E,_uniq⟩ := exists_unique_two_power_blocks (α:=ℝ × ℝ)
    (p:=(3/4:ℝ)) (q:=(3/2:ℝ)) (a:=2) (b:=1) (θ:=θ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hθ.le
    (by linarith) (by linarith)
    0 I ((2:ℝ) • I) 0 (forcing (3/2)) (by simpa only [div_one] using hrow)
    (forcing_bound _).1 (by simpa only [one_mul] using (forcing_bound (3/2)).2)
  have P := two_power_correction_unscaled (p:=(3/4:ℝ)) (q:=(3/2:ℝ))
    (a:=2) (b:=1) (θ:=θ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
    0 I ((2:ℝ) • I) 0 (forcing (3/2)) v hv E
  let u : Functions (ℝ × ℝ) := (2:ℝ) • v.1
  let w : Functions (ℝ × ℝ) := v.2
  have hu : ‖u‖≤2*θ := by
    dsimp [u];rw [norm_smul,Real.norm_eq_abs];norm_num
    linarith [(norm_fst_le v).trans hv]
  have hw : ‖w‖≤θ := (norm_snd_le v).trans hv
  have PU : ∀ x, u x=(forcing (3/2)).1 x+remainder (3/2) (w x) := by
    intro x
    have H := congrArg (fun y : Pair (ℝ × ℝ) => y.1 x) P
    simpa [rescale,blocks_apply,I,u,w] using H
  have PW : ∀ x, w x=(forcing (3/2)).2 x+2*remainder (3/4) (u x) := by
    intro x
    have H := congrArg (fun y : Pair (ℝ × ℝ) => y.2 x) P
    simpa [rescale,blocks_apply,I,u,w] using H
  refine ⟨u,w,hu,hw,?_,?_,PU,PW,?_⟩
  · have A : |w (0,0)|≤θ := (w.norm_coe_le_norm _).trans hw
    have H := power_remainder_quadratic (3/2) (show |w (0,0)|≤1/2 by linarith)
    have Q : |w (0,0)|^2≤θ^2 := (sq_le_sq₀ (abs_nonneg _) hθ.le).2 A
    have B := H.trans (mul_le_mul_of_nonneg_left Q (powerConstant_nonneg _))
    have C : powerConstant (3/2)*θ≤1/1024 := constant_radius_bound _
    have R : (forcing (3/2)).1 (0,0)=θ/16 := by
      simp [forcing,oscillatoryResidual_apply,θ];ring
    have EQ := PU (0,0)
    rw [R] at EQ
    nlinarith [(abs_le.mp B).1,mul_le_mul_of_nonneg_right C hθ.le]
  · have A : |u (0,0)|≤2*θ := (u.norm_coe_le_norm _).trans hu
    have H := remainder_quadratic (p:=(3/4:ℝ)) (by norm_num) (by norm_num)
      (show |u (0,0)|≤1/2 by linarith)
    have Q : |u (0,0)|^2≤(2*θ)^2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 A
    have B := H.trans Q
    have R : (forcing (3/2)).2 (0,0)=θ/32 := by
      simp [forcing,oscillatoryResidual_apply,θ];ring
    have EQ := PW (0,0)
    rw [R] at EQ
    nlinarith [(abs_le.mp B).1,mul_le_mul_of_nonneg_right hsmall hθ.le]
  · intro x hx
    simp [diskWeight_boundary hx]

theorem nonintegral_exponents :
    (0:ℝ)<3/4 ∧ (3/4:ℝ)<1 ∧ (1:ℝ)<3/2 ∧ (1:ℝ)<(3/4)*(3/2) := by norm_num

end PDELibNextR7.Coupled.Nonintegral
