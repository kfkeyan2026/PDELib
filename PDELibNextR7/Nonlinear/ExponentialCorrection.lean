import PDELibNextR7.Nonlinear.ExponentialRemainder
import Mathlib.Topology.MetricSpace.Contracting

/-! Bounded-continuous exponential correction with an explicit physical coefficient.
Original private PDELib implementation using mathlib (Lean community, Apache-2.0).
The inverse `L` is an explicit input: its PDE identity and any uniform weighted
bound must be proved by the linear theory before applying this theorem to a bubble.
No such estimate is hidden in the definition of a solution or a Banach space. -/
noncomputable section
open Real Set
open scoped NNReal
namespace PDELibNextR7.Nonlinear.Exponential
open BoundedContinuousFunction
variable {α : Type*} [TopologicalSpace α]

def remainderMap (v : α →ᵇ ℝ) (hv : ‖v‖≤1) : α →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => remainder (v x))
    (by unfold remainder; fun_prop)
    (Real.exp 1*‖v‖^2) (fun x => by
      have A : |v x|≤‖v‖ := v.norm_coe_le_norm x
      have H := remainder_quadratic (A.trans hv)
      simpa only [Real.norm_eq_abs] using H.trans
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 A)
          (Real.exp_pos 1).le))

@[simp] theorem remainderMap_apply (v : α →ᵇ ℝ) (hv : ‖v‖≤1) (x : α) :
    remainderMap v hv x=remainder (v x) := rfl

theorem remainderMap_quadratic (v : α →ᵇ ℝ) (hv : ‖v‖≤1) :
    ‖remainderMap v hv‖≤Real.exp 1*‖v‖^2 := by
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (Real.exp_pos 1).le (sq_nonneg _))).2
  intro x
  have A : |v x|≤‖v‖ := v.norm_coe_le_norm x
  exact (remainder_quadratic (A.trans hv)).trans
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 A)
      (Real.exp_pos 1).le)

theorem remainderMap_difference {θ : ℝ} (hθ : 0≤θ) (hθ1 : θ≤1)
    (v w : α →ᵇ ℝ) (hv : ‖v‖≤θ) (hw : ‖w‖≤θ) :
    ‖remainderMap v (hv.trans hθ1)-remainderMap w (hw.trans hθ1)‖≤
      (Real.exp 1*θ)*‖v-w‖ := by
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (mul_nonneg (Real.exp_pos 1).le hθ) (norm_nonneg _))).2
  intro x
  have A : |v x|≤θ := (v.norm_coe_le_norm x).trans hv
  have B : |w x|≤θ := (w.norm_coe_le_norm x).trans hw
  exact (remainder_difference hθ hθ1 A B).trans
    (mul_le_mul_of_nonneg_left ((v-w).norm_coe_le_norm x)
      (mul_nonneg (Real.exp_pos 1).le hθ))

def nonlinearMap (c v : α →ᵇ ℝ) (hv : ‖v‖≤1) : α →ᵇ ℝ := c*remainderMap v hv

@[simp] theorem nonlinearMap_apply (c v : α →ᵇ ℝ) (hv : ‖v‖≤1) (x : α) :
    nonlinearMap c v hv x=c x*remainder (v x) := rfl

theorem nonlinearMap_quadratic (c v : α →ᵇ ℝ) (hv : ‖v‖≤1) :
    ‖nonlinearMap c v hv‖≤‖c‖*Real.exp 1*‖v‖^2 := by
  exact (norm_mul_le _ _).trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (remainderMap_quadratic v hv) (norm_nonneg c))

theorem nonlinearMap_difference {θ : ℝ} (hθ : 0≤θ) (hθ1 : θ≤1)
    (c v w : α →ᵇ ℝ) (hv : ‖v‖≤θ) (hw : ‖w‖≤θ) :
    ‖nonlinearMap c v (hv.trans hθ1)-nonlinearMap c w (hw.trans hθ1)‖≤
      (‖c‖*Real.exp 1*θ)*‖v-w‖ := by
  unfold nonlinearMap
  rw [←mul_sub]
  exact (norm_mul_le _ _).trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (remainderMap_difference hθ hθ1 v w hv hw) (norm_nonneg c))

/-- The residual `r` is already acted on by the signed linear inverse. The theorem
does not identify it with the unprocessed PDE residual. -/
theorem exists_unique_correction {θ : ℝ} (hθ : 0≤θ) (hθ1 : θ≤1)
    (L : (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ)) (c r : α →ᵇ ℝ)
    (hL : ‖L‖*‖c‖*Real.exp 1*θ≤1/2) (hr : ‖r‖≤θ/2) :
    ∃ v : α →ᵇ ℝ, ∃ hv : ‖v‖≤θ,
      v=r+L (nonlinearMap c v (hv.trans hθ1)) ∧
      ∀ w : α →ᵇ ℝ, ∀ hw : ‖w‖≤θ,
        w=r+L (nonlinearMap c w (hw.trans hθ1)) → w=v := by
  let S := {v : α →ᵇ ℝ | ‖v‖≤θ}
  have closed : IsClosed S := isClosed_le continuous_norm continuous_const
  let : CompleteSpace S := closed.completeSpace_coe
  let : Nonempty S := ⟨⟨0,by simpa [S] using hθ⟩⟩
  let F : S → S := fun v => ⟨r+L (nonlinearMap c v.val (v.property.trans hθ1)),by
    have A := nonlinearMap_quadratic c v.val (v.property.trans hθ1)
    have B := L.le_opNorm (nonlinearMap c v.val (v.property.trans hθ1))
    have C : ‖v.val‖^2≤θ^2 := (sq_le_sq₀ (norm_nonneg _) hθ).2 v.property
    have D := norm_add_le r (L (nonlinearMap c v.val (v.property.trans hθ1)))
    have E := mul_le_mul_of_nonneg_left C (show 0≤‖c‖*Real.exp 1 by positivity)
    have G := mul_le_mul_of_nonneg_left (A.trans E) (norm_nonneg L)
    have H := mul_le_mul_of_nonneg_right hL hθ
    change ‖r+L (nonlinearMap c v.val (v.property.trans hθ1))‖≤θ
    nlinarith⟩
  have CF : ContractingWith (1/2:ℝ≥0) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    change dist (r+L (nonlinearMap c v.val (v.property.trans hθ1)))
      (r+L (nonlinearMap c w.val (w.property.trans hθ1)))≤↑(1/2:ℝ≥0)*dist v.val w.val
    simp only [dist_eq_norm]
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    rw [add_sub_add_left_eq_sub,←map_sub]
    have A := nonlinearMap_difference hθ hθ1 c v.val w.val v.property w.property
    exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left A (norm_nonneg L)).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hL (norm_nonneg (v.val-w.val))]))
  let v := CF.fixedPoint F
  have E := CF.fixedPoint_isFixedPt
  refine ⟨v.val,v.property,?_,?_⟩
  · exact (congrArg Subtype.val E).symm
  · intro w hw H
    have W : Function.IsFixedPt F ⟨w,hw⟩ := Subtype.ext H.symm
    exact congrArg Subtype.val (CF.fixedPoint_unique W)

/-- Boundary conditions are inherited from the actual range of the inverse and
the processed residual. The nonlinear map itself is not required to have zero trace. -/
theorem correction_boundary {θ : ℝ} (hθ1 : θ≤1)
    (L : (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ)) (c r v : α →ᵇ ℝ)
    (hv : ‖v‖≤θ) (H : v=r+L (nonlinearMap c v (hv.trans hθ1)))
    (B : Set α) (hr : ∀ x∈B, r x=0) (hL : ∀ f : α →ᵇ ℝ, ∀ x∈B, L f x=0) :
    ∀ x∈B, v x=0 := by
  intro x hx
  have E := congrArg (fun f : α →ᵇ ℝ => f x) H
  change v x=r x+L (nonlinearMap c v (hv.trans hθ1)) x at E
  simpa [hr x hx,hL _ x hx] using E

/-- A posteriori size estimate in the same norm as the inverse. -/
theorem correction_norm {θ : ℝ} (hθ1 : θ≤1)
    (L : (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ)) (c r v : α →ᵇ ℝ)
    (hv : ‖v‖≤θ) (hL : ‖L‖*‖c‖*Real.exp 1*θ≤1/2)
    (H : v=r+L (nonlinearMap c v (hv.trans hθ1))) : ‖v‖≤2*‖r‖ := by
  have A := nonlinearMap_quadratic c v (hv.trans hθ1)
  have B := L.le_opNorm (nonlinearMap c v (hv.trans hθ1))
  have C := mul_le_mul_of_nonneg_right hv (norm_nonneg v)
  have D := mul_le_mul_of_nonneg_left C (show 0≤‖c‖*Real.exp 1 by positivity)
  have E := mul_le_mul_of_nonneg_left A (norm_nonneg L)
  have F := mul_le_mul_of_nonneg_left D (norm_nonneg L)
  have G := mul_le_mul_of_nonneg_right hL (norm_nonneg v)
  have I := norm_add_le r (L (nonlinearMap c v (hv.trans hθ1)))
  rw [←H] at I
  nlinarith

/-- Stability under a change of processed residual, with an explicit constant.
This is useful for parameter dependence after the corresponding linear maps and
coefficients have been placed in the same normed space. -/
theorem correction_stability {θ : ℝ} (hθ : 0≤θ) (hθ1 : θ≤1)
    (L : (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ)) (c r s v w : α →ᵇ ℝ)
    (hv : ‖v‖≤θ) (hw : ‖w‖≤θ)
    (hL : ‖L‖*‖c‖*Real.exp 1*θ≤1/2)
    (Hv : v=r+L (nonlinearMap c v (hv.trans hθ1)))
    (Hw : w=s+L (nonlinearMap c w (hw.trans hθ1))) :
    ‖v-w‖≤2*‖r-s‖ := by
  have E : v-w=(r-s)+L (nonlinearMap c v (hv.trans hθ1)-
      nonlinearMap c w (hw.trans hθ1)) := by
    calc
      v-w=(r+L (nonlinearMap c v (hv.trans hθ1)))-(s+L (nonlinearMap c w (hw.trans hθ1))) := congrArg₂ (·-·) Hv Hw
      _=_ := by rw [map_sub];abel
  have A := nonlinearMap_difference hθ hθ1 c v w hv hw
  have B := L.le_opNorm (nonlinearMap c v (hv.trans hθ1)-nonlinearMap c w (hw.trans hθ1))
  have C := mul_le_mul_of_nonneg_left A (norm_nonneg L)
  have D := mul_le_mul_of_nonneg_right hL (norm_nonneg (v-w))
  have F := norm_add_le (r-s) (L (nonlinearMap c v (hv.trans hθ1)-nonlinearMap c w (hw.trans hθ1)))
  rw [←E] at F
  nlinarith

end PDELibNextR7.Nonlinear.Exponential
