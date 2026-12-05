import PDELibNextR6.Nonlinear.SublinearRemainder
import Mathlib.Topology.MetricSpace.Contracting

/-! Original private PDELib proofs using mathlib (Lean community authors, Apache-2.0).
The relative variable belongs to the usual complete space of bounded continuous
functions. Multiplication by U realizes physical perturbations; multiplication by U^p
realizes residuals. Estimates in these normalized coordinates remain uniform up to zeros
of U. The linear inverse in a PDE application must separately map the two weighted spaces. -/
noncomputable section
open Real Set
open scoped NNReal
namespace PDELibNextR6.Nonlinear.Sublinear
open BoundedContinuousFunction
variable {α : Type*} [TopologicalSpace α]

/-- Nonlinear remainder in relative coordinates, on the closed half-unit ball. -/
def relativeMap {p : ℝ} (hp : 0<p) (hp1 : p<1) (v : α →ᵇ ℝ) (hv : ‖v‖≤1/2) : α →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => remainder p (v x))
    (by unfold remainder; exact (((continuous_const.add v.continuous).rpow_const (fun _ => Or.inr hp.le)).sub continuous_const).sub (continuous_const.mul v.continuous))
    (‖v‖^2) (fun x => by
      have A : |v x|≤‖v‖ := v.norm_coe_le_norm x
      have H := remainder_quadratic hp hp1 (A.trans hv)
      simpa only [Real.norm_eq_abs] using H.trans ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 A))

@[simp] theorem relativeMap_apply {p : ℝ} (hp : 0<p) (hp1 : p<1)
    (v : α →ᵇ ℝ) (hv : ‖v‖≤1/2) (x : α) : relativeMap hp hp1 v hv x=remainder p (v x) := rfl

theorem relativeMap_quadratic {p : ℝ} (hp : 0<p) (hp1 : p<1)
    (v : α →ᵇ ℝ) (hv : ‖v‖≤1/2) : ‖relativeMap hp hp1 v hv‖≤‖v‖^2 := by
  apply BoundedContinuousFunction.norm_le (sq_nonneg _)|>.2
  intro x
  have A : |v x|≤‖v‖ := v.norm_coe_le_norm x
  exact (remainder_quadratic hp hp1 (A.trans hv)).trans ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 A)

theorem relativeMap_difference {p θ : ℝ} (hp : 0<p) (hp1 : p<1) (hθ : 0≤θ) (hhalf : θ≤1/2)
    (v w : α →ᵇ ℝ) (hv : ‖v‖≤θ) (hw : ‖w‖≤θ) :
    ‖relativeMap hp hp1 v (hv.trans hhalf)-relativeMap hp hp1 w (hw.trans hhalf)‖≤θ*‖v-w‖ := by
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hθ (norm_nonneg _))).2
  intro x
  have A : |v x|≤θ := (v.norm_coe_le_norm x).trans hv
  have B : |w x|≤θ := (w.norm_coe_le_norm x).trans hw
  have H := remainder_difference hp hp1 hθ hhalf A B
  exact H.trans (mul_le_mul_of_nonneg_left ((v-w).norm_coe_le_norm x) hθ)

/-- Interpretation of the normalized map as the physical nonlinear residual. -/
theorem relativeMap_physical {p : ℝ} (hp : 0<p) (hp1 : p<1) (U : α → ℝ)
    (hU : ∀ x, 0≤U x) (v : α →ᵇ ℝ) (hv : ‖v‖≤1/2) (x : α) :
    physicalRemainder p (U x) (U x*v x)=(U x)^p*relativeMap hp hp1 v hv x :=
  physical_normalization hp (hU x) ((v.norm_coe_le_norm x).trans hv)

/-- Solves a normalized nonlinear correction equation once a weighted linear inverse
has been supplied. The smallness assumptions concern its norm and the residual size;
all nonlinear Lipschitz and invariance estimates are proved above. -/
theorem exists_unique_correction {p θ : ℝ} (hp : 0<p) (hp1 : p<1)
    (hθ : 0≤θ) (hhalf : θ≤1/2) (L : (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ)) (r : α →ᵇ ℝ)
    (hL : ‖L‖*θ≤1/2) (hr : ‖r‖≤θ/2) :
    ∃ v : α →ᵇ ℝ, ∃ hv : ‖v‖≤θ,
      v=r+L (relativeMap hp hp1 v (hv.trans hhalf)) ∧
      ∀ w : α →ᵇ ℝ, ∀ hw : ‖w‖≤θ,
        w=r+L (relativeMap hp hp1 w (hw.trans hhalf)) → w=v := by
  let S := {v : α →ᵇ ℝ | ‖v‖≤θ}
  have closed : IsClosed S := isClosed_le continuous_norm continuous_const
  let : CompleteSpace S := closed.completeSpace_coe
  let : Nonempty S := ⟨⟨0,by simpa [S] using hθ⟩⟩
  let F : S → S := fun v => ⟨r+L (relativeMap hp hp1 v.val (v.property.trans hhalf)),by
    have A := relativeMap_quadratic hp hp1 v.val (v.property.trans hhalf)
    have B := L.le_opNorm (relativeMap hp hp1 v.val (v.property.trans hhalf))
    have C : ‖v.val‖^2≤θ^2 := (sq_le_sq₀ (norm_nonneg _) hθ).2 v.property
    have D := norm_add_le r (L (relativeMap hp hp1 v.val (v.property.trans hhalf)))
    change ‖r+L (relativeMap hp hp1 v.val (v.property.trans hhalf))‖≤θ
    nlinarith [mul_le_mul_of_nonneg_left (A.trans C) (norm_nonneg L), mul_le_mul_of_nonneg_right hL hθ]⟩
  have CF : ContractingWith (1/2:ℝ≥0) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    change dist (r+L (relativeMap hp hp1 v.val (v.property.trans hhalf)))
      (r+L (relativeMap hp hp1 w.val (w.property.trans hhalf)))≤↑(1/2:ℝ≥0)*dist v.val w.val
    simp only [dist_eq_norm]
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    rw [add_sub_add_left_eq_sub,←map_sub]
    have A := relativeMap_difference hp hp1 hθ hhalf v.val w.val v.property w.property
    exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left A (norm_nonneg L)).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hL (norm_nonneg (v.val-w.val))]))
  let v := CF.fixedPoint F
  have E := CF.fixedPoint_isFixedPt
  refine ⟨v.val,v.property,?_,?_⟩
  · exact (congrArg Subtype.val E).symm
  · intro w hw H
    have W : Function.IsFixedPt F ⟨w,hw⟩ := Subtype.ext H.symm
    exact congrArg Subtype.val (CF.fixedPoint_unique W)

end PDELibNextR6.Nonlinear.Sublinear
