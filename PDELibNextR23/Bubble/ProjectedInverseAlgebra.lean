import PDELibNextR18.Bubble.NonlinearCorrection
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Constructed linear resolvent for the projected-potential perturbation

Original private PDELib R23 proofs by OpenAI Codex /projected_inverse_r23.
The inverse below is the actual norm-convergent geometric-series unit from
Mathlib, composed with the accepted solver. Its hypotheses will be verified
for the actual geometric residual in ProjectedInverse. This algebra layer
alone asserts no general-domain PDE inverse. Retain inherited authorship and
personal research-use restrictions.
-/
noncomputable section
namespace PDELibNextR23.ProjectedInverseAlgebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Actual Neumann-series correction to a supplied base map, not an assumed inverse. -/
def solver (L K : E →L[ℝ] E) (h : ‖L.comp K‖<1) : E →L[ℝ] E :=
  (↑((Units.oneSub (L.comp K) h)⁻¹) : E →L[ℝ] E).comp L

/-- The constructed operator solves the original affine perturbation equation. -/
theorem solver_fixedpoint (L K : E →L[ℝ] E) (h : ‖L.comp K‖<1) (S : E) :
    solver L K h S=L (S+K (solver L K h S)) := by
  have H := congrArg (fun A : E →L[ℝ] E => A (L S)) (Units.val_inv (Units.oneSub (L.comp K) h))
  change solver L K h S-(L.comp K) (solver L K h S)=L S at H
  rw [map_add]
  exact (sub_eq_iff_eq_add).mp H

omit [CompleteSpace E] in
/-- The contraction bound proves uniqueness in the full coordinate space. -/
theorem fixedpoint_unique (L K : E →L[ℝ] E) (hhalf : ‖L.comp K‖≤1/2)
    {S u v : E} (hu : u=L (S+K u)) (hv : v=L (S+K v)) : u=v := by
  have H : u-v=(L.comp K) (u-v) := by
    conv_lhs => rw [hu,hv]
    rw [ContinuousLinearMap.comp_apply,map_sub,map_sub,map_add,map_add]
    abel
  have hn := (L.comp K).le_opNorm (u-v)
  rw [←H] at hn
  have hzero : ‖u-v‖=0 := by
    have hp := mul_le_mul_of_nonneg_right hhalf (norm_nonneg (u-v))
    nlinarith [norm_nonneg (u-v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

theorem solver_iff (L K : E →L[ℝ] E) (hhalf : ‖L.comp K‖≤1/2) {S u : E} :
    u=solver L K (lt_of_le_of_lt hhalf (by norm_num)) S ↔ u=L (S+K u) := by
  constructor
  · intro h
    rw [h]
    exact solver_fixedpoint _ _ _ _
  · intro hu
    exact fixedpoint_unique L K hhalf hu (solver_fixedpoint _ _ _ _)

/-- Uniform bound derived from the actual equation, with no inverse-norm premise. -/
theorem solver_apply_bound (L K : E →L[ℝ] E) {C : ℝ}
    (_hC : 0≤C) (hL : ‖L‖≤C) (hhalf : ‖L.comp K‖≤1/2) (S : E) :
    ‖solver L K (lt_of_le_of_lt hhalf (by norm_num)) S‖≤2*C*‖S‖ := by
  let u := solver L K (lt_of_le_of_lt hhalf (by norm_num)) S
  have H : u=L S+(L.comp K) u := by
    simpa only [map_add,ContinuousLinearMap.comp_apply] using solver_fixedpoint L K
      (lt_of_le_of_lt hhalf (by norm_num)) S
  have ht : ‖u‖≤‖L S‖+‖(L.comp K) u‖ := by
    calc
      ‖u‖=‖L S+(L.comp K) u‖ := congrArg norm H
      _≤_ := norm_add_le _ _
  have h₁ := L.le_of_opNorm_le hL S
  have h₂ := (L.comp K).le_of_opNorm_le hhalf u
  change ‖u‖≤_
  nlinarith

theorem solver_norm (L K : E →L[ℝ] E) {C : ℝ}
    (hC : 0≤C) (hL : ‖L‖≤C) (hhalf : ‖L.comp K‖≤1/2) :
    ‖solver L K (lt_of_le_of_lt hhalf (by norm_num))‖≤2*C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro S
  exact solver_apply_bound L K hC hL hhalf S

/-- Source stability is that of the constructed continuous linear map. -/
theorem solver_stability (L K : E →L[ℝ] E) {C : ℝ}
    (hC : 0≤C) (hL : ‖L‖≤C) (hhalf : ‖L.comp K‖≤1/2) (S Q : E) :
    ‖solver L K (lt_of_le_of_lt hhalf (by norm_num)) S-
      solver L K (lt_of_le_of_lt hhalf (by norm_num)) Q‖≤2*C*‖S-Q‖ := by
  rw [←map_sub]
  exact solver_apply_bound L K hC hL hhalf _

/-- Actual first perturbation error against the unchanged base solver. -/
theorem solver_base_error (L K : E →L[ℝ] E) {C : ℝ}
    (hC : 0≤C) (hL : ‖L‖≤C) (hhalf : ‖L.comp K‖≤1/2) (S : E) :
    ‖solver L K (lt_of_le_of_lt hhalf (by norm_num)) S-L S‖≤
      2*C*‖L.comp K‖*‖S‖ := by
  let u := solver L K (lt_of_le_of_lt hhalf (by norm_num)) S
  have H : u-L S=(L.comp K) u := by
    have H := solver_fixedpoint L K (lt_of_le_of_lt hhalf (by norm_num)) S
    rw [map_add] at H
    exact sub_eq_iff_eq_add.mpr (by simpa only [ContinuousLinearMap.comp_apply,add_comm] using H)
  change ‖u-L S‖≤_
  rw [H]
  apply ((L.comp K).le_opNorm u).trans
  have hn := solver_apply_bound L K hC hL hhalf S
  change ‖u‖≤_ at hn
  calc
    ‖L.comp K‖*‖u‖≤‖L.comp K‖*(2*C*‖S‖) :=
      mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = _ := by ring

/-- Nontriviality of the genuine base response survives the perturbation. -/
theorem solver_ne_zero (L K : E →L[ℝ] E) (h : ‖L.comp K‖<1) {S : E}
    (hS : L S≠0) : solver L K h S≠0 := by
  intro hz
  have H := solver_fixedpoint L K h S
  rw [hz,map_zero,add_zero] at H
  exact hS H.symm

end PDELibNextR23.ProjectedInverseAlgebra
