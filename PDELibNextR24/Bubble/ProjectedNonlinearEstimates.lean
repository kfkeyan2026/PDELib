import PDELibNextR24.Bubble.ProjectedNonlinearCorrection

/-!
# Quantitative estimates for the genuine projected-potential correction

Original private PDELib R24 proofs by OpenAI Codex /nonlinear_r24.
These use the actual R23 projected-potential inverse and the original weighted
source, via the credited R7 contraction and R18 estimate arguments. The radius
and coefficient bound are explicit. No supplied inverse or assumed error
bound is used. Arbitrary physical weak-candidate identification is a separate
R24 bridge. The problem remains the contained disk with three augmentations.
Retain all inherited authorship and personal research-use restrictions.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR24.ProjectedNonlinearEstimates
open PDELibNextR7.MovingProjection
open PDELibNextR8.WeightedSource
open PDELibNextR7.Nonlinear.Exponential
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16.FullLinear (inverseConstant inverseConstant_nonneg)
open PDELibNextR23
open ProjectedNonlinearCorrection

/-- Every fixed point in the explicit contraction ball has this actual bound. -/
theorem correction_bound {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region)
    (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S u : Space D) (hu : ‖u‖≤radius δ d R r)
    (H : u=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom
      (source hδ hδ1 hd hr hsep houter hball S u (hu.trans (radius_le_one (R:=R) hδ hd hr)))) :
    ‖u‖≤4*inverseConstant*‖S‖ := by
  let L := ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom
  let c := -ProjectedCoefficient.coefficient hδ hδ1 hd hr hsep houter hball
  have E : u=L S+L (nonlinearMap c u (hu.trans (radius_le_one (R:=R) hδ hd hr))) := by
    simpa only [source,map_add,ProjectedCoefficient.nonlinear,L,c] using H
  have hn := correction_norm (radius_le_one (R:=R) hδ hd hr) L c (L S) u hu
    (contraction_bound hδ hδ1 hd hr hsep houter hball hrT hT hgeom) E
  exact hn.trans (by nlinarith [L.le_of_opNorm_le (ProjectedInverse.operator_norm hδ hδ1 hd hr hsep houter hball hrT hT hgeom) S])

/-- Source stability has no extra smallness premise once both fixed points
belong to the proved contraction ball. -/
theorem source_stability {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region)
    (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S Q u v : Space D)
    (hu : ‖u‖≤radius δ d R r) (hv : ‖v‖≤radius δ d R r)
    (Hu : u=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom
      (source hδ hδ1 hd hr hsep houter hball S u (hu.trans (radius_le_one (R:=R) hδ hd hr))))
    (Hv : v=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom
      (source hδ hδ1 hd hr hsep houter hball Q v (hv.trans (radius_le_one (R:=R) hδ hd hr)))) :
    ‖u-v‖≤4*inverseConstant*‖S-Q‖ := by
  let L := ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom
  let c := -ProjectedCoefficient.coefficient hδ hδ1 hd hr hsep houter hball
  have Eu : u=L S+L (nonlinearMap c u (hu.trans (radius_le_one (R:=R) hδ hd hr))) := by
    simpa only [source,map_add,ProjectedCoefficient.nonlinear,L,c] using Hu
  have Ev : v=L Q+L (nonlinearMap c v (hv.trans (radius_le_one (R:=R) hδ hd hr))) := by
    simpa only [source,map_add,ProjectedCoefficient.nonlinear,L,c] using Hv
  have H := correction_stability (radius_pos (R:=R) hδ hd hr).le (radius_le_one (R:=R) hδ hd hr)
    L c (L S) (L Q) u v hu hv (contraction_bound hδ hδ1 hd hr hsep houter hball hrT hT hgeom) Eu Ev
  rw [←map_sub] at H
  exact H.trans (by nlinarith [L.le_of_opNorm_le (ProjectedInverse.operator_norm hδ hδ1 hd hr hsep houter hball hrT hT hgeom) (S-Q)])

/-- Equality of the actual original source implies equality of the small fixed points. -/
theorem same_source {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region)
    (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S u v : Space D)
    (hu : ‖u‖≤radius δ d R r) (hv : ‖v‖≤radius δ d R r)
    (Hu : u=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom
      (source hδ hδ1 hd hr hsep houter hball S u (hu.trans (radius_le_one (R:=R) hδ hd hr))))
    (Hv : v=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom
      (source hδ hδ1 hd hr hsep houter hball S v (hv.trans (radius_le_one (R:=R) hδ hd hr)))) : u=v := by
  have H := source_stability hδ hδ1 hd hr hsep houter hball hrT hT hgeom S S u v hu hv Hu Hv
  simpa only [sub_self,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] using H

/-- Actual error from the projected linear response is quadratic in the correction. -/
theorem linear_error {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region)
    (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S u : Space D) (hu : ‖u‖≤1)
    (H : u=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom (source hδ hδ1 hd hr hsep houter hball S u hu)) :
    ‖u-ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom S‖≤
      (2*inverseConstant)*(8+residualConstant d R r*δ)*Real.exp 1*‖u‖^2 := by
  let L := ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom
  have E : u-L S=L (ProjectedCoefficient.nonlinear hδ hδ1 hd hr hsep houter hball u hu) := by
    calc
      u-L S=L (source hδ hδ1 hd hr hsep houter hball S u hu)-L S := congrArg (fun v => v-L S) H
      _ = _ := by rw [source,map_add,add_sub_cancel_left]
  change ‖u-L S‖≤_
  rw [E]
  exact (L.le_of_opNorm_le (ProjectedInverse.operator_norm hδ hδ1 hd hr hsep houter hball hrT hT hgeom) _).trans
    (by
      simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left
        (ProjectedCoefficient.nonlinear_quadratic hδ hδ1 hd hr hsep houter hball u hu)
        (mul_nonneg (by norm_num) inverseConstant_nonneg)))

/-- Genuine quadratic deviation, measured against the original weighted source. -/
theorem linear_error_source {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region)
    (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S u : Space D) (hu : ‖u‖≤radius δ d R r)
    (H : u=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom
      (source hδ hδ1 hd hr hsep houter hball S u (hu.trans (radius_le_one (R:=R) hδ hd hr)))) :
    ‖u-ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom S‖≤
      32*inverseConstant^3*(8+residualConstant d R r*δ)*Real.exp 1*‖S‖^2 := by
  have hb := correction_bound hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu H
  have C := inverseConstant_nonneg
  have K := coefficientBound_nonneg (R:=R) hδ hd hr
  have hs : ‖u‖^2≤(4*inverseConstant*‖S‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb
  have hc : 0≤(2*inverseConstant)*(8+residualConstant d R r*δ)*Real.exp 1 := by positivity
  exact (linear_error hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u (hu.trans (radius_le_one (R:=R) hδ hd hr)) H).trans
    ((mul_le_mul_of_nonneg_left hs hc).trans_eq (by ring))

end PDELibNextR24.ProjectedNonlinearEstimates
