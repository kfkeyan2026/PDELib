import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-!
# Quantitative closed-ball contraction used on the actual PDE complement

Original private PDELib R37 proofs by OpenAI Codex (contributor fixedpoint_r37).
This general lemma exposes its local Lipschitz and zero-response bounds; the
physical application proves them from the R36 inverse and actual R23 residual.
It makes no assertion of a PDE inverse or a nonlinear residual estimate.
Mathlib contributors' authorship and licenses retained. Personal research only.
-/
noncomputable section
open Set Metric
open scoped NNReal
namespace PDELibNextR37.ComplementContraction

/-- Local contraction on a genuine complete normed space, with uniqueness in
its actual closed ball and an a posteriori estimate by the zero response. -/
theorem exists_unique_fixedPoint {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (F : E → E) {θ : ℝ} (hθ : 0≤θ)
    (hzero : ‖F 0‖≤θ/2)
    (hlip : ∀ u v : E, ‖u‖≤θ → ‖v‖≤θ →
      ‖F u-F v‖≤(1/2:ℝ)*‖u-v‖) :
    ∃ w : E, ‖w‖≤θ ∧ w=F w ∧ ‖w‖≤2*‖F 0‖ ∧
      ∀ v : E, ‖v‖≤θ → v=F v → v=w := by
  let B := {u : E | ‖u‖≤θ}
  have hc : IsClosed B := isClosed_le continuous_norm continuous_const
  let : CompleteSpace B := hc.completeSpace_coe
  let : Nonempty B := ⟨⟨0,by simpa [B] using hθ⟩⟩
  have hf (u : E) (hu : ‖u‖≤θ) : ‖F u‖≤θ := by
    have H := hlip u 0 hu (by simpa using hθ)
    simp only [sub_zero] at H
    have H' := norm_add_le (F u-F 0) (F 0)
    rw [sub_add_cancel] at H'
    linarith
  let G : B → B := fun u => ⟨F u.val,hf u.val u.property⟩
  have hg : ContractingWith (1/2:ℝ≥0) G := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (F u.val) (F v.val)≤↑(1/2:ℝ≥0)*dist u.val v.val
    simp only [dist_eq_norm]
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact hlip u.val v.val u.property v.property
  let w := hg.fixedPoint G
  have hw : w.val=F w.val := (congrArg Subtype.val hg.fixedPoint_isFixedPt).symm
  refine ⟨w.val,w.property,hw,?_,?_⟩
  · have H := hlip w.val 0 w.property (by simpa using hθ)
    simp only [sub_zero] at H
    have H' := norm_add_le (F w.val-F 0) (F 0)
    rw [sub_add_cancel,←hw] at H'
    rw [←hw] at H
    linarith
  · intro v hv H
    have hv' : Function.IsFixedPt G ⟨v,hv⟩ := Subtype.ext H.symm
    exact congrArg Subtype.val (hg.fixedPoint_unique hv')

/-- A geometric small-scale choice for an inverse constant C and a proved
residual coefficient q. The actual nonlinear application uses this radius. -/
def radiusFactor (C q : ℝ) : ℝ := 2*C*(q+1)

def smallScale (C q : ℝ) : ℝ :=
  min (1/(q+1)) (min (1/(radiusFactor C q+1))
    (1/(2*(C*(q+9*Real.exp 1*radiusFactor C q)+1))))

theorem radiusFactor_pos {C q : ℝ} (hC : 0<C) (hq : 0≤q) :
    0<radiusFactor C q := by unfold radiusFactor; positivity

theorem smallScale_pos {C q : ℝ} (hC : 0<C) (hq : 0≤q) :
    0<smallScale C q := by
  have hK := radiusFactor_pos hC hq
  unfold smallScale
  positivity

/-- The radius tends linearly to zero and closes the genuine exponential
Lipschitz constant; no target contraction bound is supplied. -/
theorem smallScale_bounds {C q δ : ℝ} (hC : 0<C) (hq : 0≤q)
    (hδ : 0<δ) (hsmall : δ<smallScale C q) :
    0<radiusFactor C q*δ ∧ radiusFactor C q*δ≤1 ∧
      C*q*δ≤(radiusFactor C q*δ)/2 ∧
      C*(q*δ+(8+q*δ)*Real.exp 1*(radiusFactor C q*δ))≤1/2 := by
  let K := radiusFactor C q
  have hK : 0<K := radiusFactor_pos hC hq
  have hdq : δ<1/(q+1) := hsmall.trans_le (min_le_left _ _)
  have hrest := hsmall.trans_le (min_le_right _ _)
  have hdK : δ<1/(K+1) := hrest.trans_le (min_le_left _ _)
  have hdL : δ<1/(2*(C*(q+9*Real.exp 1*K)+1)) := hrest.trans_le (min_le_right _ _)
  have hqδ : q*δ≤1 := by
    have H := (lt_div_iff₀ (by positivity : 0<q+1)).mp hdq
    nlinarith
  have hKδ : K*δ≤1 := by
    have H := (lt_div_iff₀ (by positivity : 0<K+1)).mp hdK
    nlinarith
  have hz : C*q*δ≤(K*δ)/2 := by dsimp [K,radiusFactor]; nlinarith
  refine ⟨mul_pos hK hδ,hKδ,hz,?_⟩
  have he := Real.exp_pos 1
  have H := (lt_div_iff₀ (by positivity : 0<2*(C*(q+9*Real.exp 1*K)+1))).mp hdL
  have hb : C*(q+9*Real.exp 1*K)*δ≤1/2 := by nlinarith
  calc
    _ ≤ C*(q*δ+9*Real.exp 1*(K*δ)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : 8+q*δ≤9) he.le) (mul_nonneg hK.le hδ.le)
    _ = C*(q+9*Real.exp 1*K)*δ := by ring
    _ ≤ 1/2 := hb

end PDELibNextR37.ComplementContraction
