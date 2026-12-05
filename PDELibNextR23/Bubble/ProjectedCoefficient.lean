import PDELibNextR18.Bubble.NonlinearCoefficient

/-!
# Actual matched projected-bubble coefficients on regular planar domains

Original private PDELib R23 proofs by OpenAI Codex /geometry_plan_r23.
The potential uses the original physical matchingLoad times exp(projected),
not exp(projected) alone. The R7/R8 Perron projection and actual weighted
residual give its difference from the whole-bubble potential. Multiplication
by that actual difference is constructed as a bounded linear map, whose
small norm follows from geometry. All inherited authorship and private
research-use restrictions remain. These are all-domain coefficient estimates;
a zero-extended inner-disk solution need not satisfy a global weak PDE because
its interface flux has not been removed. No general-domain inverse is claimed.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR23.ProjectedCoefficient
open PDELibNextR7.MovingProjection
open PDELibNextR8.WeightedSource
open PDELibNextR18

/-- The actual potential in the linearization of the matched original Gelfand PDE. -/
def potential (D : Domain) (δ : ℝ) (ξ x : ℂ) : ℝ :=
  matchingLoad D (δ^2) ξ*Real.exp (projected D (δ^2) ξ x)

theorem potential_pos (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ x : ℂ) :
    0<potential D δ ξ x :=
  mul_pos (matchingLoad_positive (sq_pos_of_pos hδ) D ξ) (Real.exp_pos _)

/-- The coefficient difference is exactly the original physical PDE residual. -/
theorem potential_difference {D : Domain} {δ d : ℝ} {ξ x : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (hx : x∈D.region) :
    NonlinearCoefficient.potential δ ξ x-potential D δ ξ x=gelfandResidual D (δ^2) ξ x := by
  unfold gelfandResidual potential NonlinearCoefficient.potential
  rw [projected_equation_exp (sq_pos_of_pos hδ) hd hsep hx]

/-- The signed physical difference V_whole − V_projected, in the original
weighted source coordinates. Its size is proved, not supplied. -/
def defect {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) : Space D :=
  PDELibNextR8.WeightedSource.residual (sq_pos_of_pos hδ) hδ1 hd hr hsep houter hball

@[simp] theorem defect_apply {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (x : D.region) :
    defect hδ hδ1 hd hr hsep houter hball x=
      sourceWeight (δ^2) ξ x*(NonlinearCoefficient.potential δ ξ x-potential D δ ξ x) := by
  rw [defect,residual_apply,potential_difference hδ hd hsep x.property]

theorem defect_decode {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (x : D.region) :
    decode D (δ^2) ξ (defect hδ hδ1 hd hr hsep houter hball) x=
      NonlinearCoefficient.potential δ ξ x-potential D δ ξ x := by
  unfold decode
  rw [defect_apply]
  field_simp [(weight_positive (sq_pos_of_pos hδ) ξ x).ne']

/-- Uniform first-order smallness in the scale δ, derived from pure geometry. -/
theorem defect_norm {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) :
    ‖defect hδ hδ1 hd hr hsep houter hball‖≤residualConstant d R r*δ := by
  simpa only [defect,Real.sqrt_sq hδ.le] using
    residual_norm (sq_pos_of_pos hδ) hδ1 hd hr hsep houter hball

/-- Multiplication by the genuine physical coefficient difference, with
unweighted correction coordinates and weighted output source coordinates. -/
def perturbation {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) : Space D →L[ℝ] Space D :=
  LinearMap.mkContinuous
    { toFun := fun u => defect hδ hδ1 hd hr hsep houter hball*u
      map_add' := fun u v => mul_add _ u v
      map_smul' := by
        intro c u
        ext x
        change defect hδ hδ1 hd hr hsep houter hball x*(c*u x)=
          c*(defect hδ hδ1 hd hr hsep houter hball x*u x)
        ring }
    (residualConstant d R r*δ) (fun u =>
      (norm_mul_le _ u).trans (mul_le_mul_of_nonneg_right
        (defect_norm hδ hδ1 hd hr hsep houter hball) (norm_nonneg u)))

@[simp] theorem perturbation_apply {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (u : Space D) :
    perturbation hδ hδ1 hd hr hsep houter hball u=
      defect hδ hδ1 hd hr hsep houter hball*u := rfl

theorem perturbation_decode {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (u : Space D) (x : D.region) :
    decode D (δ^2) ξ (perturbation hδ hδ1 hd hr hsep houter hball u) x=
      (NonlinearCoefficient.potential δ ξ x-potential D δ ξ x)*u x := by
  unfold decode
  change (defect hδ hδ1 hd hr hsep houter hball x*u x)/sourceWeight (δ^2) ξ x=_
  rw [defect_apply]
  field_simp [(weight_positive (sq_pos_of_pos hδ) ξ x).ne']

theorem perturbation_norm {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) :
    ‖perturbation hδ hδ1 hd hr hsep houter hball‖≤residualConstant d R r*δ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (residualConstant_nonneg d R r hd hr) hδ.le)
  intro u
  exact (norm_mul_le _ u).trans (mul_le_mul_of_nonneg_right
    (defect_norm hδ hδ1 hd hr hsep houter hball) (norm_nonneg u))

/-- The actual matched projected coefficient, in the same original source norm. -/
def coefficient {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) : Space D :=
  NonlinearCoefficient.coefficient D hδ ξ-defect hδ hδ1 hd hr hsep houter hball

@[simp] theorem coefficient_apply {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (x : D.region) :
    coefficient hδ hδ1 hd hr hsep houter hball x=sourceWeight (δ^2) ξ x*potential D δ ξ x := by
  change NonlinearCoefficient.coefficient D hδ ξ x-defect hδ hδ1 hd hr hsep houter hball x=_
  rw [NonlinearCoefficient.coefficient_apply,defect_apply]
  ring

theorem coefficient_decode {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (x : D.region) :
    decode D (δ^2) ξ (coefficient hδ hδ1 hd hr hsep houter hball) x=potential D δ ξ x := by
  unfold decode
  rw [coefficient_apply]
  field_simp [(weight_positive (sq_pos_of_pos hδ) ξ x).ne']

theorem coefficient_norm {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) :
    ‖coefficient hδ hδ1 hd hr hsep houter hball‖≤8+residualConstant d R r*δ := by
  exact (norm_sub_le _ _).trans (add_le_add
    (NonlinearCoefficient.coefficient_norm D hδ ξ)
    (defect_norm hδ hδ1 hd hr hsep houter hball))

end PDELibNextR23.ProjectedCoefficient
