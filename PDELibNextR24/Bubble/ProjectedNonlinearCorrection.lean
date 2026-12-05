import PDELibNextR23.Bubble.ProjectedInverse
import PDELibNextR23.Bubble.ProjectedCoefficientNonlinear

/-!
# Genuine nonlinear corrections for the matched projected-potential disk inverse

Original private PDELib R24 proofs by OpenAI Codex /nonlinear_r24.
The true R23 Neumann inverse and the actual signed exponential remainder
are used in the original weighted source space. The inverse is not supplied
as a hypothesis. Geometric scale smallness and an explicit original-source
smallness suffice. The PDE interpretation remains on the contained disk,
with three computed augmentation multipliers; no full-domain or Robin
closure is claimed here. Inherited PDELib/Mathlib authorship and personal
research-use restrictions are retained.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR24.ProjectedNonlinearCorrection
open PDELibNextR7.MovingProjection
open PDELibNextR8.WeightedSource
open PDELibNextR7.Nonlinear.Exponential
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16.FullLinear (inverseConstant inverseConstant_nonneg)
open PDELibNextR23

/-- The explicit nonlinear contraction radius, using the actual improved coefficient bound. -/
def radius (δ d R r : ℝ) : ℝ :=
  1/(1+4*inverseConstant*(8+residualConstant d R r*δ)*Real.exp 1)

theorem coefficientBound_nonneg {δ d R r : ℝ} (hδ : 0<δ) (hd : 0<d) (hr : 0<r) :
    0≤8+residualConstant d R r*δ := by
  have H := residualConstant_nonneg d R r hd hr
  positivity

theorem radius_pos {δ d R r : ℝ} (hδ : 0<δ) (hd : 0<d) (hr : 0<r) :
    0<radius δ d R r := by
  have H := coefficientBound_nonneg (R:=R) hδ hd hr
  have C := inverseConstant_nonneg
  unfold radius
  positivity

theorem radius_le_one {δ d R r : ℝ} (hδ : 0<δ) (hd : 0<d) (hr : 0<r) :
    radius δ d R r≤1 := by
  have H := coefficientBound_nonneg (R:=R) hδ hd hr
  have C := inverseConstant_nonneg
  unfold radius
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [mul_nonneg (mul_nonneg C H) (Real.exp_pos (1:ℝ)).le]

theorem radius_contraction {δ d R r : ℝ} (hδ : 0<δ) (hd : 0<d) (hr : 0<r) :
    (2*inverseConstant)*(8+residualConstant d R r*δ)*Real.exp 1*radius δ d R r≤1/2 := by
  have H := coefficientBound_nonneg (R:=R) hδ hd hr
  have C := inverseConstant_nonneg
  unfold radius
  have hp : 0<1+4*inverseConstant*(8+residualConstant d R r*δ)*Real.exp 1 := by positivity
  rw [←mul_div_assoc,mul_one]
  apply (div_le_iff₀ hp).2
  nlinarith

/-- The original source plus the actual signed projected-potential exponential remainder. -/
def source {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (S u : Space D) (hu : ‖u‖≤1) : Space D :=
  S+ProjectedCoefficient.nonlinear hδ hδ1 hd hr hsep houter hball u hu

@[simp] theorem source_apply {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (S u : Space D) (hu : ‖u‖≤1) (x : D.region) :
    source hδ hδ1 hd hr hsep houter hball S u hu x=S x-
      sourceWeight (δ^2) ξ x*ProjectedCoefficient.potential D δ ξ x*remainder (u x) := by
  simp [source,ProjectedCoefficient.nonlinear_apply,sub_eq_add_neg]

@[simp] theorem source_zero {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (S : Space D) (hzero : ‖(0:Space D)‖≤1) :
    source hδ hδ1 hd hr hsep houter hball S 0 hzero=S := by
  rw [source,ProjectedCoefficient.nonlinear_zero,add_zero]

theorem source_decode {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (S u : Space D) (hu : ‖u‖≤1) (x : D.region) :
    decode D (δ^2) ξ (source hδ hδ1 hd hr hsep houter hball S u hu) x=
      decode D (δ^2) ξ S x-ProjectedCoefficient.potential D δ ξ x*(Real.exp (u x)-1-u x) := by
  unfold decode
  rw [source_apply,sub_div]
  unfold remainder
  field_simp [(weight_positive (sq_pos_of_pos hδ) ξ x).ne']

/-- Quantitative contraction of the true inverse and true coefficient. -/
theorem contraction_bound {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region)
    (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) :
    ‖ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom‖*
      ‖-ProjectedCoefficient.coefficient hδ hδ1 hd hr hsep houter hball‖*Real.exp 1*radius δ d R r≤1/2 := by
  apply le_trans _ (radius_contraction (R:=R) hδ hd hr)
  rw [norm_neg]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul (ProjectedInverse.operator_norm hδ hδ1 hd hr hsep houter hball hrT hT hgeom)
        (ProjectedCoefficient.coefficient_norm hδ hδ1 hd hr hsep houter hball) (norm_nonneg _)
        (mul_nonneg (by norm_num) inverseConstant_nonneg)) (Real.exp_pos 1).le)
      (radius_pos (R:=R) hδ hd hr).le

/-- Small original sources have actual nonlinear fixed points; no inverse or
contraction estimate is supplied as an analytic premise. -/
theorem exists_correction {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region)
    (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2)
    (S : Space D) (hsource : 2*inverseConstant*‖S‖≤radius δ d R r/2) :
    ∃ u : Space D, ∃ hu : ‖u‖≤radius δ d R r,
      u=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom
        (source hδ hδ1 hd hr hsep houter hball S u (hu.trans (radius_le_one (R:=R) hδ hd hr))) ∧
      ‖u‖≤4*inverseConstant*‖S‖ ∧
      ∀ v : Space D, ∀ hv : ‖v‖≤radius δ d R r,
        v=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom
          (source hδ hδ1 hd hr hsep houter hball S v (hv.trans (radius_le_one (R:=R) hδ hd hr))) → v=u := by
  let L := ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom
  let c := -ProjectedCoefficient.coefficient hδ hδ1 hd hr hsep houter hball
  have hL : ‖L‖≤2*inverseConstant := ProjectedInverse.operator_norm hδ hδ1 hd hr hsep houter hball hrT hT hgeom
  have hcontract : ‖L‖*‖c‖*Real.exp 1*radius δ d R r≤1/2 :=
    contraction_bound hδ hδ1 hd hr hsep houter hball hrT hT hgeom
  have hs : ‖L S‖≤radius δ d R r/2 := (L.le_of_opNorm_le hL S).trans hsource
  obtain ⟨u,hu,H,hunique⟩ := exists_unique_correction (radius_pos (R:=R) hδ hd hr).le
    (radius_le_one (R:=R) hδ hd hr) L c (L S) hcontract hs
  have H' : u=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom
      (source hδ hδ1 hd hr hsep houter hball S u (hu.trans (radius_le_one (R:=R) hδ hd hr))) := by
    simpa only [source,map_add,ProjectedCoefficient.nonlinear,L,c] using H
  refine ⟨u,hu,H',?_,?_⟩
  · have hn := correction_norm (radius_le_one (R:=R) hδ hd hr) L c (L S) u hu hcontract H
    exact hn.trans (by nlinarith [L.le_of_opNorm_le hL S])
  · intro v hv Hv
    apply hunique v hv
    simpa only [source,map_add,ProjectedCoefficient.nonlinear,L,c] using Hv

/-- Nonzero actual linear response forces the nonlinear correction to be nonzero. -/
theorem correction_ne_zero {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region)
    (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S u : Space D) (hu : ‖u‖≤1)
    (H : u=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom (source hδ hδ1 hd hr hsep houter hball S u hu))
    (hresponse : ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom S≠0) : u≠0 := by
  intro hu0
  subst u
  have E : (0:Space D)=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom S := by simpa using H
  exact hresponse E.symm

/-- The true coordinate vanishes off the physical disk; this is not a global weak-PDE assertion. -/
theorem fixedpoint_off {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region)
    (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S u : Space D) (hu : ‖u‖≤1)
    (H : u=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom (source hδ hδ1 hd hr hsep houter hball S u hu))
    (x : D.region) (hx : (x:ℂ)∉closedBall ξ (δ*Real.exp T)) : u x=0 := by
  have E := congrArg (fun v : Space D => v x) H
  exact E.trans (ProjectedInverse.operator_off hδ hδ1 hd hr hsep houter hball hrT hT hgeom _ x hx)

end PDELibNextR24.ProjectedNonlinearCorrection
