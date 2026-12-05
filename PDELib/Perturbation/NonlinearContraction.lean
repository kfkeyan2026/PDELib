module

/-
Extracted for PDELib from Planar1011/NonlinearBanachContraction.lean.
The original statement and proof are retained, with namespace adaptation.
See inventory/sources.tsv for sources, credits and licensing.
-/
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Metric
namespace PDELib.Perturbation.NonlinearContraction
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A genuine Banach contraction follows from the operator, residual and
nonlinear bounds. Existence of the correction is a conclusion, not an input. -/
theorem inverse_nonlinear_fixed_point
    (L : F →L[ℝ] E) (R : F) (N : E → F) {p a r CL CR CN : ℝ}
    (hp : 0 < p) (_ha : 0 ≤ a) (hr : 0 < r)
    (hCL : 0 ≤ CL) (_hCR : 0 ≤ CR) (hCN : 0 ≤ CN)
    (hL : ‖L‖ ≤ CL*p) (hR : ‖R‖ ≤ CR*a/p)
    (hsize : 2*CL*CR*a ≤ r) (hsmall : CL*CN*p^2*r ≤ 1/2)
    (hN : ∀ w : E, ‖w‖ ≤ r → ‖N w‖ ≤ CN*p*‖w‖^2)
    (hLip : ∀ w z : E, ‖w‖ ≤ r → ‖z‖ ≤ r →
      ‖N w-N z‖ ≤ CN*p*r*‖w-z‖) :
    ∃ w : E, ‖w‖ ≤ r ∧ L (-R+N w)=w ∧
      ∀ z : E, ‖z‖ ≤ r → L (-R+N z)=z → z=w := by
  let T : E → E := fun w => L (-R+N w)
  have hT (w : E) (hw : ‖w‖ ≤ r) : ‖T w‖ ≤ r := by
    have hn : ‖N w‖ ≤ CN*p*r^2 := (hN w hw).trans
      (mul_le_mul_of_nonneg_left (sq_le_sq₀ (norm_nonneg _) hr.le |>.mpr hw) (mul_nonneg hCN hp.le))
    calc
      _ ≤ ‖L‖*‖-R+N w‖ := L.le_opNorm _
      _ ≤ (CL*p)*(CR*a/p+CN*p*r^2) :=
        mul_le_mul hL ((norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add hR hn))
          (norm_nonneg _) (mul_nonneg hCL hp.le)
      _ = CL*CR*a+(CL*CN*p^2*r)*r := by field_simp
      _ ≤ r := by nlinarith [mul_le_mul_of_nonneg_right hsmall hr.le]
  have hLipT (w z : E) (hw : ‖w‖ ≤ r) (hz : ‖z‖ ≤ r) :
      ‖T w-T z‖ ≤ (1/2)*‖w-z‖ := by
    have he : T w-T z=L (N w-N z) := by dsimp [T]; rw [← L.map_sub]; congr 1; abel
    rw [he]
    calc
      _ ≤ ‖L‖*‖N w-N z‖ := L.le_opNorm _
      _ ≤ (CL*p)*(CN*p*r*‖w-z‖) := mul_le_mul hL (hLip w z hw hz)
        (norm_nonneg _) (mul_nonneg hCL hp.le)
      _ = (CL*CN*p^2*r)*‖w-z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have hmap : MapsTo T (closedBall (0:E) r) (closedBall (0:E) r) := by
    intro w hw
    simpa only [mem_closedBall,dist_zero_right] using hT w (by simpa using hw)
  have hc : ContractingWith (1/2) (hmap.restrict T _ _) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro w z
    simpa only [Subtype.dist_eq,dist_eq_norm,MapsTo.val_restrict_apply,
      NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hLipT w z
      (by simpa only [mem_closedBall,dist_zero_right] using w.property)
      (by simpa only [mem_closedBall,dist_zero_right] using z.property)
  obtain ⟨w,hw,hfix,_,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmap hc (mem_closedBall_self hr.le)
    (edist_ne_top (0:E) (T 0))
  have hwr : ‖w‖ ≤ r := by simpa using hw
  refine ⟨w,hwr,hfix,?_⟩
  intro z hz hzf
  have hd := hLipT z w hz hwr
  rw [show T z=z from hzf,show T w=w from hfix] at hd
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (z-w)]))

/-- The original radius M*a can be chosen once, before p and all maps. -/
theorem inverse_nonlinear_fixed_point_scaled
    (L : F →L[ℝ] E) (R : F) (N : E → F) {p a M CL CR CN : ℝ}
    (hp : 0 < p) (ha : 0 < a) (hM : 0 < M)
    (hCL : 0 ≤ CL) (hCR : 0 ≤ CR) (hCN : 0 ≤ CN)
    (hL : ‖L‖ ≤ CL*p) (hR : ‖R‖ ≤ CR*a/p)
    (hsize : 2*CL*CR ≤ M) (hsmall : CL*CN*M*p^2*a ≤ 1/2)
    (hN : ∀ w : E, ‖w‖ ≤ M*a → ‖N w‖ ≤ CN*p*‖w‖^2)
    (hLip : ∀ w z : E, ‖w‖ ≤ M*a → ‖z‖ ≤ M*a →
      ‖N w-N z‖ ≤ CN*p*(M*a)*‖w-z‖) :
    ∃ w : E, ‖w‖ ≤ M*a ∧ L (-R+N w)=w ∧
      ∀ z : E, ‖z‖ ≤ M*a → L (-R+N z)=z → z=w := by
  apply inverse_nonlinear_fixed_point L R N hp ha.le (mul_pos hM ha) hCL hCR hCN hL hR
  · exact mul_le_mul_of_nonneg_right hsize ha.le
  · nlinarith [hsmall]
  · exact hN
  · exact hLip

end PDELib.Perturbation.NonlinearContraction
