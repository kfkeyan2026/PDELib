import PDELibNextR19.Bubble.ProjectionRemainder

/-!
# Actual normalized first-order remainder: value and centre derivative estimates

Original private PDELib R19 proofs by OpenAI Codex /projection_r19. At every
positive squared scale, these are definitions built from the actual Perron
family, its regular limit, and its constructed first coefficient. The normalized
remainder and its actual centre derivative are uniformly O(a). This proves
neither a Robin Hessian nor full mixed spatial/parameter regularity, and does not
alter the inherited family's zero-default definition at nonpositive scale.
Inherited authorship and personal research-use restrictions are retained.
-/
noncomputable section
open Set Real
namespace PDELibNextR19.ProjectionRemainderNormalized
open PDELibNextR7.MovingProjection
open PDELibNextR8
open PDELibNextR14
open PDELibNextR18.ProjectionAsymptotic
open PDELibNextR19.ProjectionRemainder

def remainderFamily (D : Domain) (a : ℝ) (ξ : ℂ) : C(closure D.region,ℝ) :=
  ProjectionJoint.family D (a,ξ)-HarmonicCenter.regularFunction D ξ-
    a • coefficientFamily D ξ

def remainderDerivative (D : Domain) {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) :
    ℂ →L[ℝ] C(closure D.region,ℝ) :=
  PDELibNextR18.ProjectionAsymptotic.centerDerivative D ha ξ-
    HarmonicCenter.centerDerivative D hd hsep-
    a • PDELibNextR19.ProjectionRemainder.centerDerivative D hd hsep

theorem remainderFamily_hasFDerivAt {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) :
    HasFDerivAt (remainderFamily D a) (remainderDerivative D ha hd hsep) ξ :=
  ((family_center_hasFDerivAt D ha ξ).sub
    (HarmonicCenter.regularFunction_hasFDerivAt hd hsep)).sub
    ((coefficientFamily_hasFDerivAt hd hsep).const_smul a)

theorem remainderFamily_norm_le {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) (hsmall : a≤d^2/2) :
    ‖remainderFamily D a ξ‖≤(4/d^4)*a^2 := by
  unfold remainderFamily
  rw [coefficientFamily_eq_limitFunction hd hsep]
  exact family_remainder_bound ha hd hsep hsmall

theorem remainderDerivative_norm_le {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) :
    ‖remainderDerivative D ha hd hsep‖≤(4/d^5)*a^2 :=
  centerDerivative_remainder_bound ha hd hsep

/-- Normalization by the positive squared scale; no limit point is silently filled in. -/
def normalizedFamily (D : Domain) (a : ℝ) (ξ : ℂ) : C(closure D.region,ℝ) :=
  a⁻¹ • remainderFamily D a ξ

def normalizedDerivative (D : Domain) {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) :
    ℂ →L[ℝ] C(closure D.region,ℝ) :=
  a⁻¹ • remainderDerivative D ha hd hsep

theorem normalizedFamily_hasFDerivAt {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) :
    HasFDerivAt (normalizedFamily D a) (normalizedDerivative D ha hd hsep) ξ :=
  (remainderFamily_hasFDerivAt ha hd hsep).const_smul a⁻¹

theorem normalizedFamily_norm_le {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) (hsmall : a≤d^2/2) :
    ‖normalizedFamily D a ξ‖≤(4/d^4)*a := by
  rw [normalizedFamily,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
  calc
    _≤a⁻¹*((4/d^4)*a^2) := mul_le_mul_of_nonneg_left
      (remainderFamily_norm_le ha hd hsep hsmall) (inv_nonneg.mpr ha.le)
    _=(4/d^4)*a := by field_simp

theorem normalizedDerivative_norm_le {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) :
    ‖normalizedDerivative D ha hd hsep‖≤(4/d^5)*a := by
  unfold normalizedDerivative
  calc
    _≤‖a⁻¹‖*‖remainderDerivative D ha hd hsep‖ := ContinuousLinearMap.opNorm_smul_le _ _
    _=a⁻¹*‖remainderDerivative D ha hd hsep‖ := by
      rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
    _≤a⁻¹*((4/d^5)*a^2) := mul_le_mul_of_nonneg_left
      (remainderDerivative_norm_le ha hd hsep) (inv_nonneg.mpr ha.le)
    _=(4/d^5)*a := by field_simp

end PDELibNextR19.ProjectionRemainderNormalized
