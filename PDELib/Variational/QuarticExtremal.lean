module

public import PDELib.Variational.QuarticVariation
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic

/-! Norm attainment by a compact operator from a real Hilbert space and the
quartic Dirichlet variational equation for a compact L⁴ value map. 
证明紧算子在实 Hilbert 空间单位球上的范数达到并应用于四次能量。
-/
@[expose] public section
noncomputable section
open Set Metric Filter InnerProductSpace MeasureTheory
open scoped Topology InnerProductSpace

namespace PDELib.Variational

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A compact operator from a real Hilbert space attains its norm at a unit
vector. A norming functional at an extreme image point lifts via Riesz. -/
theorem compact_norm_attained (j : H →L[ℝ] F) (hj : IsCompactOperator j) (hn : j ≠ 0) :
    ∃ w : H, ‖w‖ = 1 ∧ ‖j w‖ = ‖j‖ := by
  let S := j '' closedBall (0 : H) 1
  have hS : IsCompact (closure S) := hj.isCompact_closure_image_closedBall 1
  have hz : (0 : F) ∈ S := ⟨0, by simp, map_zero j⟩
  obtain ⟨y, hy, hmax⟩ := hS.exists_isMaxOn ⟨0, subset_closure hz⟩ continuous_norm.continuousOn
  have hJ : ‖j‖ ≤ ‖y‖ := ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun x hx =>
    hmax (subset_closure ⟨x, by simp [hx], rfl⟩)
  have hpos : 0 < ‖y‖ := (norm_pos_iff.mpr hn).trans_le hJ
  obtain ⟨g, hg, hgy⟩ := exists_dual_vector ℝ y hpos.ne'
  let p := (toDual ℝ H).symm (g.comp j)
  have hp : ‖p‖ = ‖g.comp j‖ := (toDual ℝ H).symm.norm_map _
  have hgy' : g y ≤ ‖g.comp j‖ := by
    apply (closure_minimal (t := {z : F | g z ≤ ‖g.comp j‖}) ?_
      (isClosed_le g.continuous continuous_const)) hy
    rintro z ⟨x, hx, rfl⟩
    have hx' : ‖x‖ ≤ 1 := by simpa using hx
    calc g (j x) ≤ ‖(g.comp j) x‖ := le_abs_self _
         _ ≤ ‖g.comp j‖ * ‖x‖ := (g.comp j).le_opNorm _
         _ ≤ ‖g.comp j‖ := by simpa using mul_le_mul_of_nonneg_left hx' (norm_nonneg _)
  rw [hgy, ← hp] at hgy'
  have hp' := hpos.trans_le hgy'
  let w : H := ‖p‖⁻¹ • p
  have hw : ‖w‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hp')
  have hgp : g (j p) = ‖p‖^2 := by
    calc g (j p) = (toDual ℝ H p) p := by simp [p]
         _ = ‖p‖^2 := real_inner_self_eq_norm_sq _
  have hgw : g (j w) = ‖p‖ := by
    simp only [w, map_smul, smul_eq_mul, hgp]
    field_simp
  refine ⟨w, hw, le_antisymm (by simpa [hw] using j.le_opNorm w) ?_⟩
  calc ‖j‖ ≤ ‖p‖ := hJ.trans hgy'
       _ = g (j w) := hgw.symm
       _ ≤ ‖g (j w)‖ := le_abs_self _
       _ ≤ ‖j w‖ := by simpa [hg] using g.le_opNorm (j w)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
local instance : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩

/-- The fourth power of the scalar L⁴ norm is the quartic integral. -/
theorem norm_four_eq_integral (f : Lp ℝ 4 μ) : ‖f‖^4 = ∫ x, f x ^ 4 ∂μ := by
  have h : ‖f‖ = (∫ x, f x ^ 4 ∂μ)^((4:ℝ)⁻¹) := by
    rw [Lp.norm_def, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num)
      (by norm_num) (Lp.memLp f).aestronglyMeasurable]
    norm_num [Real.norm_eq_abs, ← abs_pow, Even.pow_abs (by decide : Even 4)]
  rw [h]
  exact Real.rpow_inv_natCast_pow (integral_nonneg (fun x => by positivity)) (by norm_num)

omit [CompleteSpace H] in
private theorem line_integral (j : H →L[ℝ] Lp ℝ 4 μ) (w v : H) (t : ℝ) :
    (∫ x, (j w x + t * j v x)^4 ∂μ) = ‖j (w + t • v)‖^4 := by
  rw [norm_four_eq_integral, map_add, map_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (j w) (t • j v), Lp.coeFn_smul t (j v)] with x ha hs
  simp only [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul]

omit [CompleteSpace H] in
private theorem quartic_multiplier (j : H →L[ℝ] Lp ℝ 4 μ) (w : H) (hw : ‖w‖ = 1)
    (hjw : ‖j w‖ = ‖j‖) (v : H) :
    (∫ x, j w x ^ 3 * j v x ∂μ) = ‖j‖ ^ 4 * inner ℝ w v := by
  let f (t : ℝ) := (∫ x, (j w x + t * j v x)^4 ∂μ) - ‖j‖^4 * (‖w + t • v‖^2)^2
  have hmax : IsLocalMax f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change f t ≤ f 0
    have h := pow_le_pow_left₀ (norm_nonneg _) (j.le_opNorm (w + t • v)) 4
    simp only [f, line_integral, zero_smul, add_zero, hw, hjw, one_pow, mul_one, sub_self]
    rw [mul_pow] at h
    nlinarith
  have hline : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add w
  have hd := (hasDerivAt_integral_quartic_zero (Lp.memLp (j w)) (Lp.memLp (j v))).sub
    ((hline.norm_sq.pow 2).const_mul (‖j‖^4))
  have he := hmax.hasDerivAt_eq_zero hd
  simp only [zero_smul, add_zero, hw, one_pow, mul_one] at he
  linear_combination he / 4

/-- For every nonzero compact L⁴ value map on a real Hilbert energy space,
a nonzero element solves the cubic variational equation against every energy
test. The equation is obtained from a maximizer and a rescaling. -/
theorem exists_nonzero_quartic (j : H →L[ℝ] Lp ℝ 4 μ) (hj : IsCompactOperator j)
    (hn : j ≠ 0) :
    ∃ u : H, j u ≠ 0 ∧ ∀ v : H, inner ℝ u v = ∫ x, (j u x)^3 * j v x ∂μ := by
  obtain ⟨w, hw, hjw⟩ := compact_norm_attained j hj hn
  have hjpos : 0 < ‖j‖ := norm_pos_iff.mpr hn
  let c : ℝ := (‖j‖^2)⁻¹
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hjw' : j w ≠ 0 := norm_pos_iff.mp (hjw ▸ hjpos)
  refine ⟨c • w, by simpa [hc] using hjw', ?_⟩
  intro v
  have he := quartic_multiplier j w hw hjw v
  have ha : (∫ x, (j (c • w) x)^3 * j v x ∂μ) = c^3 * ∫ x, j w x ^ 3 * j v x ∂μ := by
    rw [← integral_const_mul, map_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c (j w)] with x hx
    simp only [hx, Pi.smul_apply, smul_eq_mul]
    ring
  rw [ha, he, real_inner_smul_left]
  dsimp [c]
  field_simp

end PDELib.Variational
