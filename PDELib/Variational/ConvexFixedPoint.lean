module

public import PDELib.Variational.SchauderFixedPoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Tactic

/-! Schauder's fixed point theorem on a closed convex subset of a real
Hilbert space. The metric projection is a nonexpansive retraction. 
在实 Hilbert 空间的闭凸集上证明具有相对紧像的连续自映射存在不动点。
-/
public section
open Metric Set InnerProductSpace
open scoped NNReal InnerProductSpace
namespace PDELib.Variational.ConvexFixedPoint
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Metric projection onto a nonempty closed convex set fixes that set and is nonexpansive. -/
theorem exists_nonexpansive_retraction {C : Set H} (hne : C.Nonempty) (hc : IsClosed C)
    (hconv : Convex ℝ C) :
    ∃ P : H → H, LipschitzWith 1 P ∧ (∀ x, P x ∈ C) ∧ ∀ x ∈ C, P x = x := by
  choose P hP hmin using exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hconv
  have hp (x : H) := (norm_eq_iInf_iff_real_inner_le_zero hconv (hP x)).mp (hmin x)
  refine ⟨P, LipschitzWith.of_dist_le_mul (fun x y => ?_), hP, fun x hx => ?_⟩
  · simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    by_cases he : P x = P y
    · simp [he]
    have hxy := hp x (P y) (hP y)
    have hyx := hp y (P x) (hP x)
    rw [← neg_sub (P x) (P y), inner_neg_right] at hxy
    have hcs := real_inner_le_norm (x-y) (P x-P y)
    have hdecomp : x-y = (x-P x) + (P x-P y) - (y-P y) := by abel
    nth_rw 1 [hdecomp] at hcs
    rw [inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq] at hcs
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr he))
    nlinarith
  · have hz := hp x x hx
    rw [real_inner_self_eq_norm_sq] at hz
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-P x)]))).symm

/-- Schauder's compact fixed-point principle on an arbitrary nonempty closed
convex subset of a real Hilbert space. The image may lie in any compact set. -/
theorem exists_fixed_point
    {C K : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (F : H → H) (hf : ContinuousOn F C) (hself : MapsTo F C C)
    (hk : IsCompact K) (himage : MapsTo F C K) : ∃ x ∈ C, F x = x := by
  obtain ⟨R,hR,hKR⟩ := hk.isBounded.subset_closedBall_lt 0 (0 : H)
  obtain ⟨P,hPlip,hPC,hfix⟩ := exists_nonexpansive_retraction hne hclosed hconv
  let G (x : H) := R⁻¹ • F (P (R • x))
  have hsc : Continuous (fun x : H => R • x) := continuous_const.smul continuous_id
  have hisc : Continuous (fun x : H => R⁻¹ • x) := continuous_const.smul continuous_id
  have hG : Continuous G := hisc.comp ((hf.comp_continuous hPlip.continuous hPC).comp hsc)
  have hGb : MapsTo G (closedBall 0 1) (closedBall 0 1) := by
    intro x _
    have hnorm : ‖F (P (R • x))‖ ≤ R := by simpa using hKR (himage (hPC _))
    change R⁻¹ • F (P (R • x)) ∈ closedBall 0 1
    simpa [norm_smul, abs_of_pos hR, hR.ne'] using
      (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hR.le))
  obtain ⟨x,_,hx⟩ := SchauderFixedPoint.on_unit_ball G hG.continuousOn hGb (hk.image hisc)
    (fun y _ => ⟨F (P (R • y)), himage (hPC _), rfl⟩)
  have he : F (P (R • x)) = R • x := by
    simpa [G, smul_smul, hR.ne'] using congrArg (R • ·) hx
  have hmem : R • x ∈ C := he ▸ hself (hPC _)
  rw [hfix _ hmem] at he
  exact ⟨R • x, hmem, he⟩

end PDELib.Variational.ConvexFixedPoint
