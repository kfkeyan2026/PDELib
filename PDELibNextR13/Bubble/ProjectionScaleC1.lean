import PDELibNextR13.Bubble.ProjectionScaleDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Uniform C¹ scale dependence of the actual Perron bubble correction

Original private PDELib R13 proofs, 2026. The reciprocal boundary derivative
gives an explicit scale-independent Lipschitz bound after the maximum principle.
The conclusion concerns the actual Banach-valued correction, with no regularity
assumption on a solution operator. All inherited author/source notices remain.
-/
noncomputable section
open Set Real Filter Topology
open scoped ContDiff
namespace PDELibNextR13.ProjectionScaleC1
open PDELibNextR7.MovingProjection
open PDELibNextR13 ProjectionScale ProjectionScaleDerivative

theorem slope_sub_bound {a b d : ℝ} {ξ z : ℂ} (ha : 0≤a) (hb : 0≤b)
    (hd : 0<d) (hsep : d≤‖z-ξ‖) :
    |ProjectionScale.slope a ξ z-ProjectionScale.slope b ξ z|≤(2/d^4)*|a-b| := by
  have hr : d^2≤sqDist ξ z := (sq_le_sq₀ hd.le (norm_nonneg _)).mpr hsep
  have hp : 0<d^2 := sq_pos_of_pos hd
  have hA : 0<a+sqDist ξ z := by linarith
  have hB : 0<b+sqDist ξ z := by linarith
  have hden : d^4≤(a+sqDist ξ z)*(b+sqDist ξ z) := by
    calc
      _ = d^2*d^2 := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) hp.le hA.le
  have he : ProjectionScale.slope a ξ z-ProjectionScale.slope b ξ z=
      2*(b-a)/((a+sqDist ξ z)*(b+sqDist ξ z)) := by
    unfold ProjectionScale.slope
    field_simp
    ring
  rw [he,abs_div,abs_mul,abs_of_pos (mul_pos hA hB),show |(2:ℝ)|=2 by norm_num,
    abs_sub_comm b a]
  calc
    2*|a-b|/((a+sqDist ξ z)*(b+sqDist ξ z))≤2*|a-b|/d^4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by ring

theorem derivative_sub_bound {D : Domain} {a b d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hb : 0<b) (hd : 0<d) (hsep : Separated D d ξ) :
    ∀ z ∈ closure D.region,
      |derivative D a ξ z-derivative D b ξ z|≤(2/d^4)*|a-b| :=
  lift_stability D (slope_continuous ha ξ).continuousOn
    (slope_continuous hb ξ).continuousOn
    (fun z hz => slope_sub_bound ha.le hb.le hd (hsep z hz))

/-- Quantitative uniform-norm continuity of the actual derivative, with no
dependence on either positive bubble scale in the displayed constant. -/
theorem deriv_family_sub_bound {D : Domain} {a b d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hb : 0<b) (hd : 0<d) (hsep : Separated D d ξ) :
    ‖deriv (family D ξ) a-deriv (family D ξ) b‖≤(2/d^4)*|a-b| := by
  rw [(family_hasDerivAt D ξ ha).deriv,(family_hasDerivAt D ξ hb).deriv]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖derivativeFunction D ξ ha z-derivativeFunction D ξ hb z‖≤_
  rw [derivativeFunction_apply,derivativeFunction_apply,Real.norm_eq_abs]
  exact derivative_sub_bound ha hb hd hsep z z.property

theorem deriv_family_continuousAt {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) :
    ContinuousAt (deriv (family D ξ)) a := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let K : ℝ := 2/d^4
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨min (a/2) (ε/K),by positivity,?_⟩
  intro b hb
  have hbsmall : |b-a|<a/2 := by
    simpa only [Real.dist_eq] using hb.trans_le (min_le_left _ _)
  have hbpos : 0<b := by have := (abs_lt.mp hbsmall).1; linarith
  rw [dist_eq_norm]
  apply (deriv_family_sub_bound hbpos ha hd hsep).trans_lt
  have hεsmall : |b-a|<ε/K := by
    simpa only [Real.dist_eq] using hb.trans_le (min_le_right _ _)
  calc
    K*|b-a|<K*(ε/K) := mul_lt_mul_of_pos_left hεsmall hK
    _ = ε := by field_simp

/-- Actual C¹ scale regularity in the uniform norm over the whole closed domain. -/
theorem family_contDiffOn {D : Domain} {d : ℝ} {ξ : ℂ}
    (hd : 0<d) (hsep : Separated D d ξ) :
    ContDiffOn ℝ 1 (family D ξ) (Ioi 0) := by
  have H : ContDiffOn ℝ ((0:ℕ∞ω)+1) (family D ξ) (Ioi 0) := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
    refine ⟨fun a ha => (family_hasDerivAt D ξ ha).differentiableAt.differentiableWithinAt,
      by norm_num,?_⟩
    apply contDiffOn_zero.mpr
    intro a ha
    exact (deriv_family_continuousAt ha hd hsep).continuousWithinAt
  exact H

end PDELibNextR13.ProjectionScaleC1
