import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Tactic

/-! Quantitative stability of a nondegenerate reduced equation.
Original PDELib Lean implementation, 2026. For private research only.
This is the finite-dimensional reduction stage (valid also in Banach spaces);
it does not supply any PDE projection or reduced-error estimate. -/
noncomputable section
open Set Metric
namespace PDELibNextR7.Reduction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Derivative closeness to an invertible linearization gives a unique nearby
zero. The inverse bound and the residual determine the displacement explicitly. -/
theorem exists_unique_zero (F : E → E) (D : E → E →L[ℝ] E)
    (H : E ≃L[ℝ] E) (c : E) {r ε : ℝ}
    (hr : 0 < r) (_hε : 0 ≤ ε)
    (hderiv : ∀ x ∈ closedBall c r, HasFDerivWithinAt F (D x) (closedBall c r) x)
    (hclose : ∀ x ∈ closedBall c r, ‖D x - H.toContinuousLinearMap‖ ≤ ε)
    (hsmall : ‖H.symm.toContinuousLinearMap‖ * ε ≤ 1/2)
    (hresidual : ‖H.symm (F c)‖ ≤ r/2) :
    ∃ x ∈ closedBall c r, F x = 0 ∧
      ‖x-c‖ ≤ 2*‖H.symm (F c)‖ ∧
      ∀ y ∈ closedBall c r, F y = 0 → y = x := by
  let A := H.symm.toContinuousLinearMap
  let T : E → E := fun x => x-A (F x)
  have hTderiv (x : E) (hx : x ∈ closedBall c r) :
      HasFDerivWithinAt T ((ContinuousLinearMap.id ℝ E)-A.comp (D x)) (closedBall c r) x :=
    (hasFDerivWithinAt_id x _).sub ((A.hasFDerivAt.comp_hasFDerivWithinAt x (hderiv x hx)))
  have hid : A.comp H.toContinuousLinearMap = ContinuousLinearMap.id ℝ E := by
    ext x; exact H.symm_apply_apply x
  have hbound (x : E) (hx : x ∈ closedBall c r) :
      ‖ContinuousLinearMap.id ℝ E-A.comp (D x)‖ ≤ (1/2:ℝ) := by
    have he : ContinuousLinearMap.id ℝ E-A.comp (D x) =
        -A.comp (D x-H.toContinuousLinearMap) := by
      rw [ContinuousLinearMap.comp_sub, hid]; abel
    rw [he,norm_neg]
    calc
      _ ≤ ‖A‖*‖D x-H.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖A‖*ε := mul_le_mul_of_nonneg_left (hclose x hx) (norm_nonneg _)
      _ ≤ _ := hsmall
  have hLip (x y : E) (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
      ‖T x-T y‖ ≤ (1/2:ℝ)*‖x-y‖ :=
    (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le hTderiv hbound hy hx
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hmap : MapsTo T (closedBall c r) (closedBall c r) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    calc
      ‖T x-c‖ ≤ ‖T x-T c‖+‖T c-c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (1/2)*‖x-c‖+‖H.symm (F c)‖ := by
        gcongr
        · exact hLip x c hx hc
        · simp [T,A]
      _ ≤ r := by
        have hx' : ‖x-c‖ ≤ r := by simpa [mem_closedBall,dist_eq_norm] using hx
        linarith
  have hcontract : ContractingWith (1/2) (hmap.restrict T _ _) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    simpa only [Subtype.dist_eq,dist_eq_norm,MapsTo.val_restrict_apply,
      NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hLip x y x.property y.property
  obtain ⟨x,hx,hfix,_,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmap hcontract hc (edist_ne_top c (T c))
  have hFx : F x = 0 := by
    have hA : A (F x) = 0 := by
      have : x-A (F x)=x := hfix
      exact sub_eq_self.mp this
    exact H.symm.injective (by simpa [A] using hA)
  refine ⟨x,hx,hFx,?_,?_⟩
  · have hd := hLip x c hx hc
    rw [hfix] at hd
    have ht : ‖T c-c‖ = ‖H.symm (F c)‖ := by simp [T,A]
    have := norm_sub_le_norm_sub_add_norm_sub x (T c) c
    rw [ht] at this
    linarith
  · intro y hy hFy
    have hyfix : T y=y := by simp [T,hFy]
    have hd := hLip y x hy hx
    rw [hyfix,hfix] at hd
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y-x)]))

end PDELibNextR7.Reduction
