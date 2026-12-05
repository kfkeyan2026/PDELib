import PDELibNextR6.Nonlinear.WeightedMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Concrete clients for the sublinear weighted estimates.
Original private PDELib proofs; the real power, sine, and bounded continuous function
APIs are from mathlib (Lean community authors, Apache-2.0). No external PDE claim is
encoded here. The final fixed point is a nonlinear weighted correction example; its
linear map is the identity, not an elliptic PDE inverse. -/
noncomputable section
open Real Set BoundedContinuousFunction
namespace PDELibNextR6.Nonlinear.Sublinear.Examples

/-- A nonconstant profile, positive on the open unit disk and zero on its boundary. -/
def diskWeight (x : ℝ × ℝ) : ℝ := max 0 (1-x.1^2-x.2^2)

theorem diskWeight_nonneg (x : ℝ × ℝ) : 0≤diskWeight x := le_max_left _ _

theorem diskWeight_positive {x : ℝ × ℝ} (hx : x.1^2+x.2^2<1) : 0<diskWeight x := by
  exact lt_of_lt_of_le (by linarith : 0<1-x.1^2-x.2^2) (le_max_right _ _)

theorem diskWeight_boundary {x : ℝ × ℝ} (hx : x.1^2+x.2^2=1) : diskWeight x=0 := by
  have E : 1-x.1^2-x.2^2=0 := by linarith
  simp [diskWeight,E]

theorem diskWeight_nonconstant : diskWeight (0,0)≠diskWeight (1,0) := by
  norm_num [diskWeight]

/-- An independent pair of relative perturbations, both nonzero in the disk. -/
def negativePerturbation (x : ℝ × ℝ) : ℝ := diskWeight x*(-7/16)
def positivePerturbation (x : ℝ × ℝ) : ℝ := diskWeight x*(1/4)

theorem perturbations_distinct {x : ℝ × ℝ} (hx : x.1^2+x.2^2<1) :
    negativePerturbation x≠positivePerturbation x := by
  have H := diskWeight_positive hx
  unfold negativePerturbation positivePerturbation
  nlinarith

theorem perturbations_boundary {x : ℝ × ℝ} (hx : x.1^2+x.2^2=1) :
    negativePerturbation x=0 ∧ positivePerturbation x=0 := by
  simp [negativePerturbation,positivePerturbation,diskWeight_boundary hx]

/-- A nonzero square-root Taylor remainder: this client is not a zero perturbation. -/
theorem negativePerturbation_remainder_at_center :
    physicalRemainder (1/2) (diskWeight (0,0)) (negativePerturbation (0,0))= -1/32 := by
  norm_num [physicalRemainder,negativePerturbation,diskWeight]

theorem disk_quadratic (x : ℝ × ℝ) :
    |physicalRemainder (1/2) (diskWeight x) (negativePerturbation x)|≤
      (49/256)*(diskWeight x)^(1/2:ℝ) := by
  have H := physical_weighted (p:=(1/2:ℝ)) (v:=(-7/16:ℝ))
    (by norm_num) (by norm_num) (diskWeight_nonneg x) (by norm_num)
  calc
    _≤(diskWeight x)^(1/2:ℝ)*|(-7/16:ℝ)|^2 := H
    _=(49/256)*(diskWeight x)^(1/2:ℝ) := by norm_num [mul_comm]

theorem disk_difference (x : ℝ × ℝ) :
    |physicalRemainder (1/2) (diskWeight x) (negativePerturbation x)-
      physicalRemainder (1/2) (diskWeight x) (positivePerturbation x)|≤
      (11/32)*(diskWeight x)^(1/2:ℝ) := by
  have H := physical_difference (p:=(1/2:ℝ)) (θ:=(1/2:ℝ))
    (v:=(-7/16:ℝ)) (w:=(1/4:ℝ)) (by norm_num) (by norm_num)
    (diskWeight_nonneg x) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  calc
    _≤(diskWeight x)^(1/2:ℝ)*(1/2)*|(-7/16:ℝ)-(1/4:ℝ)| := H
    _=(11/32)*(diskWeight x)^(1/2:ℝ) := by norm_num;ring

/-- A nonconstant positive source in the complete relative-variable space. -/
def oscillatoryResidual : (ℝ × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (2+Real.sin x.1)/32)
    ((continuous_const.add (Real.continuous_sin.comp continuous_fst)).div_const 32)
    (3/32) (fun x => by
      have A := Real.neg_one_le_sin x.1
      have B := Real.sin_le_one x.1
      rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤(2+Real.sin x.1)/32)]
      linarith)

@[simp] theorem oscillatoryResidual_apply (x : ℝ × ℝ) :
    oscillatoryResidual x=(2+Real.sin x.1)/32 := rfl

theorem oscillatoryResidual_norm : ‖oscillatoryResidual‖≤3/32 := by
  apply (BoundedContinuousFunction.norm_le (by norm_num : (0:ℝ)≤3/32)).2
  intro x
  change ‖(2+Real.sin x.1)/32‖≤3/32
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [Real.neg_one_le_sin x.1] : 0≤(2+Real.sin x.1)/32)]
  linarith [Real.sin_le_one x.1]

/-- A genuine nonzero correction for the square-root nonlinearity, with a variable
source. Its realization U*v vanishes on the disk boundary and solves the displayed
pointwise weighted equation. This theorem makes no claim of solving an elliptic PDE. -/
theorem disk_weighted_correction :
    ∃ v : (ℝ × ℝ) →ᵇ ℝ, ‖v‖≤1/4 ∧ v (0,0)≠0 ∧
      (∀ x, v x=oscillatoryResidual x+remainder (1/2) (v x)) ∧
      (∀ x, (diskWeight x)^(1/2:ℝ)*v x =
        (diskWeight x)^(1/2:ℝ)*oscillatoryResidual x+
          physicalRemainder (1/2) (diskWeight x) (diskWeight x*v x)) ∧
      (∀ x : ℝ × ℝ, x.1^2+x.2^2=1 → diskWeight x*v x=0) := by
  have hL : ‖ContinuousLinearMap.id ℝ ((ℝ × ℝ) →ᵇ ℝ)‖*(1/4:ℝ)≤1/2 := by
    have H := ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=((ℝ × ℝ) →ᵇ ℝ))
    linarith
  obtain ⟨v,hv,E,_unique⟩ := exists_unique_correction (p:=(1/2:ℝ)) (θ:=(1/4:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (ContinuousLinearMap.id ℝ ((ℝ × ℝ) →ᵇ ℝ)) oscillatoryResidual hL
    (by linarith [oscillatoryResidual_norm])
  have P : ∀ x, v x=oscillatoryResidual x+remainder (1/2) (v x) := by
    intro x
    have H := congrArg (fun f : (ℝ × ℝ) →ᵇ ℝ => f x) E
    exact H
  refine ⟨v,hv,?_,P,?_,?_⟩
  · intro hz
    have H := P (0,0)
    norm_num [hz,oscillatoryResidual_apply,remainder] at H
  · intro x
    rw [physical_normalization (by norm_num : (0:ℝ)<1/2) (diskWeight_nonneg x)
      ((v.norm_coe_le_norm x).trans (by linarith : ‖v‖≤1/2))]
    conv_lhs => rw [P x]
    ring
  · intro x hx
    rw [diskWeight_boundary hx,zero_mul]

end PDELibNextR6.Nonlinear.Sublinear.Examples
