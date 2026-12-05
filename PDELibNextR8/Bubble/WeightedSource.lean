import PDELibNextR7.Bubble.ProjectionWeightedResidual
import PDELibNextR7.Nonlinear.ExponentialCorrection

/-!
# The physical weighted source space and the actual projection residual

Original Lean proofs for private PDELib research, 2026. The harmonic projection
and residual are the attributed R7 construction; Banach-space infrastructure is
mathlib (Lean community, Apache-2.0). No external source code is copied here.

A source is represented by its weighted coordinate `W f` in bounded continuous
functions on the open domain. Decoding is division by the strictly positive
physical weight, so this is a complete source space with an exact physical
interpretation, not an assumed inverse estimate. The actual PDE residual is
constructed as an element of this space with the R7 scale-small norm bound.
-/
noncomputable section
open Set Metric Real BoundedContinuousFunction
namespace PDELibNextR8.WeightedSource
open PDELibNextR7.MovingProjection

/-- Complete Banach coordinates for physical sources; decoding below fixes the
scale-dependent norm rather than identifying it with the unweighted norm. -/
abbrev Space (D : Domain) := BoundedContinuousFunction D.region ℝ

example (D : Domain) : CompleteSpace (Space D) := inferInstance

theorem weight_positive {a : ℝ} (ha : 0<a) (ξ z : ℂ) :
    0<sourceWeight a ξ z := by
  have hq : 0<a+sqDist ξ z := by unfold sqDist; positivity
  unfold sourceWeight
  exact div_pos (pow_pos (Real.sqrt_pos.mpr hq) _) (Real.sqrt_pos.mpr ha)

theorem weight_continuous (a : ℝ) (ξ : ℂ) : Continuous (sourceWeight a ξ) := by
  unfold sourceWeight sqDist
  fun_prop

/-- The physical source corresponding to a weighted Banach coordinate. -/
def decode (D : Domain) (a : ℝ) (ξ : ℂ) (F : Space D) (z : D.region) : ℝ :=
  F z/sourceWeight a ξ z

theorem decode_continuous (D : Domain) {a : ℝ} (ha : 0<a) (ξ : ℂ) (F : Space D) :
    Continuous (decode D a ξ F) :=
  F.continuous.div ((weight_continuous a ξ).comp continuous_subtype_val)
    (fun z => (weight_positive ha ξ z).ne')

@[simp] theorem weighted_decode (D : Domain) {a : ℝ} (ha : 0<a) (ξ : ℂ)
    (F : Space D) (z : D.region) :
    sourceWeight a ξ z*decode D a ξ F z=F z := by
  unfold decode
  field_simp [(weight_positive ha ξ z).ne']

theorem decode_injective (D : Domain) {a : ℝ} (ha : 0<a) (ξ : ℂ) :
    Function.Injective (decode D a ξ) := by
  intro F G h
  ext z
  have H := congrArg (fun f => sourceWeight a ξ z*f z) h
  change sourceWeight a ξ z*decode D a ξ F z=sourceWeight a ξ z*decode D a ξ G z at H
  rw [weighted_decode D ha ξ F z,weighted_decode D ha ξ G z] at H
  exact H

theorem decoded_bound (D : Domain) {a : ℝ} (ha : 0<a) (ξ : ℂ)
    (F : Space D) (z : D.region) :
    sourceWeight a ξ z*|decode D a ξ F z|≤‖F‖ := by
  rw [←abs_of_pos (weight_positive ha ξ z),←abs_mul,weighted_decode D ha ξ F z]
  exact F.norm_coe_le_norm z

theorem norm_le_iff (D : Domain) {a : ℝ} (ha : 0<a) (ξ : ℂ)
    (F : Space D) {M : ℝ} (hM : 0≤M) :
    ‖F‖≤M ↔ ∀ z : D.region, sourceWeight a ξ z*|decode D a ξ F z|≤M := by
  constructor
  · intro h z
    exact (decoded_bound D ha ξ F z).trans h
  · intro h
    apply (BoundedContinuousFunction.norm_le hM).2
    intro z
    have H := h z
    rw [←abs_of_pos (weight_positive ha ξ z),←abs_mul,weighted_decode D ha ξ F z] at H
    exact H

/-- Every continuous physical source with a finite weighted bound is represented. -/
def encode (D : Domain) (a : ℝ) (ξ : ℂ) (f : D.region → ℝ)
    (hf : Continuous f) (M : ℝ)
    (hb : ∀ z : D.region, |sourceWeight a ξ z*f z|≤M) : Space D :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => sourceWeight a ξ z*f z)
    (((weight_continuous a ξ).comp continuous_subtype_val).mul hf) M
    (fun z => by simpa only [Real.norm_eq_abs] using hb z)

@[simp] theorem encode_apply (D : Domain) (a : ℝ) (ξ : ℂ) (f : D.region → ℝ)
    (hf : Continuous f) (M : ℝ) (hb : ∀ z : D.region, |sourceWeight a ξ z*f z|≤M)
    (z : D.region) : encode D a ξ f hf M hb z=sourceWeight a ξ z*f z := rfl

theorem decode_encode (D : Domain) {a : ℝ} (ha : 0<a) (ξ : ℂ) (f : D.region → ℝ)
    (hf : Continuous f) (M : ℝ) (hb : ∀ z : D.region, |sourceWeight a ξ z*f z|≤M) :
    decode D a ξ (encode D a ξ f hf M hb)=f := by
  funext z
  change (sourceWeight a ξ z*f z)/sourceWeight a ξ z=f z
  field_simp [(weight_positive ha ξ z).ne']

/-- Continuity of the actual PDE residual follows from its proved density formula,
not from an unsupported assertion that arbitrary second derivatives are continuous. -/
theorem residual_continuous {D : Domain} {a d : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hsep : Separated D d ξ) :
    Continuous (fun z : D.region => gelfandResidual D a ξ z) := by
  have hH : Continuous (fun z : D.region => regularLift D ξ z) :=
    ((regularLift_harmonic hd hsep).2.mono subset_closure).domRestrict
  have hE : Continuous (fun z : D.region => error D a ξ z) :=
    (((error_harmonic_bounds ha.le hd hsep).1.2).mono subset_closure).domRestrict
  have hq : Continuous (fun z : D.region => a+sqDist ξ z) := by unfold sqDist; fun_prop
  have hq0 (z : D.region) : (a+sqDist ξ z)^2≠0 := by
    have H : 0<a+sqDist ξ z := by unfold sqDist; positivity
    positivity
  have hdensity : Continuous (fun z : D.region => 8*a/(a+sqDist ξ z)^2) :=
    continuous_const.div (hq.pow 2) hq0
  have hformula : (fun z : D.region => gelfandResidual D a ξ z)=
      (fun z : D.region => (8*a/(a+sqDist ξ z)^2)*
        (1-Real.exp (regularLift D ξ z-regularLift D ξ ξ+error D a ξ z))) := by
    funext z
    exact projected_gelfand_residual ha hd hsep z.property
  rw [hformula]
  exact hdensity.mul (continuous_const.sub (Real.continuous_exp.comp ((hH.sub continuous_const).add hE)))

theorem residualConstant_nonneg (d R r : ℝ) (hd : 0<d) (hr : 0<r) :
    0≤residualConstant d R r := by
  have hM := regularAmplitude_nonneg d R
  unfold residualConstant exponentCap
  positivity

/-- The real, unprocessed Gelfand residual in the physical source space. -/
def residual {D : Domain} {a d R r : ℝ} {ξ : ℂ}
    (ha : 0<a) (ha1 : a≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hball : closedBall ξ r ⊆ D.region) : Space D :=
  encode D a ξ (fun z : D.region => gelfandResidual D a ξ z)
    (residual_continuous ha hd hsep) (residualConstant d R r*Real.sqrt a)
    (fun z => by
      rw [abs_mul,abs_of_pos (weight_positive ha ξ z)]
      exact weighted_projected_residual ha ha1 hd hr hsep houter hball z z.property)

@[simp] theorem residual_apply {D : Domain} {a d R r : ℝ} {ξ : ℂ}
    (ha : 0<a) (ha1 : a≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hball : closedBall ξ r ⊆ D.region) (z : D.region) :
    residual ha ha1 hd hr hsep houter hball z=
      sourceWeight a ξ z*gelfandResidual D a ξ z := rfl

theorem residual_norm {D : Domain} {a d R r : ℝ} {ξ : ℂ}
    (ha : 0<a) (ha1 : a≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hball : closedBall ξ r ⊆ D.region) :
    ‖residual ha ha1 hd hr hsep houter hball‖≤residualConstant d R r*Real.sqrt a := by
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (residualConstant_nonneg d R r hd hr) (Real.sqrt_nonneg _))).2
  intro z
  rw [Real.norm_eq_abs,residual_apply,abs_mul,abs_of_pos (weight_positive ha ξ z)]
  exact weighted_projected_residual ha ha1 hd hr hsep houter hball z z.property

theorem residual_decode {D : Domain} {a d R r : ℝ} {ξ : ℂ}
    (ha : 0<a) (ha1 : a≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀ w ∈ frontier D.region, ‖w-ξ‖≤R)
    (hball : closedBall ξ r ⊆ D.region) :
    decode D a ξ (residual ha ha1 hd hr hsep houter hball)=
      fun z : D.region => gelfandResidual D a ξ z :=
  decode_encode D ha ξ _ _ _ _

end PDELibNextR8.WeightedSource
