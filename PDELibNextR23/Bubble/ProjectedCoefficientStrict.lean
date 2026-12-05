import PDELibNextR23.Bubble.ProjectedCoefficient
import PDELibNextR8.Bubble.WeightedCorrectionData

/-!
# A genuine nonzero matched potential defect and the original coefficient

Original private PDELib R23 proofs by OpenAI Codex /geometry_plan_r23.
The accepted R8 WeightedCorrectionData coefficient is explicitly identified
with the new Banach-operator coefficient; no duplicate physical model is
introduced. A strict lower bound for the actual Perron boundary correction
proves a genuine positive center discrepancy, so the perturbation is not
merely an estimate on a potentially zero object. The domain data are geometric;
no error sign or lower estimate is assumed. Retain all inherited attribution
and private personal research-use restrictions.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR23.ProjectedCoefficient
open PDELibNextR7.MovingProjection
open PDELibNextR8 WeightedSource
open PDELibNextR18

/-- Exact agreement with the original R8 physical coefficient. -/
theorem potential_eq_original (D : Domain) (δ : ℝ) (ξ x : ℂ) :
    potential D δ ξ x=WeightedCorrectionData.coefficient D (δ^2) ξ x := rfl

/-- The old actual coefficient and the improved operator coefficient are one
bounded continuous function; only the quantitative bound has been strengthened. -/
theorem coefficient_eq_original {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) :
    coefficient hδ hδ1 hd hr hsep houter hball=
      WeightedCorrectionData.weightedCoefficient (sq_pos_of_pos hδ) hδ1 hd hsep houter
        (subset_closure (hball (mem_closedBall_self hr.le))) := by
  ext x
  rw [coefficient_apply,WeightedCorrectionData.weightedCoefficient_apply,potential_eq_original]

/-- An upper bound on the boundary distance gives a strict lower defect datum. -/
theorem defectData_lower {a d R : ℝ} {ξ x : ℂ}
    (ha : 0<a) (hd : 0<d) (hR : 0<R)
    (hlo : d≤‖x-ξ‖) (hhi : ‖x-ξ‖≤R) :
    2*Real.log (1+a/R^2)≤defectData a ξ x := by
  have hs : 0<sqDist ξ x := sq_pos_of_pos (hd.trans_le hlo)
  have hsq : sqDist ξ x≤R^2 := (sq_le_sq₀ (norm_nonneg _) hR.le).mpr hhi
  have hq : a/R^2≤a/sqDist ξ x := div_le_div_of_nonneg_left ha.le hs hsq
  have H := Real.log_le_log (show 0<1+a/R^2 by positivity)
    (show 1+a/R^2≤1+a/sqDist ξ x by linarith)
  unfold defectData
  linarith

/-- The Perron solution itself has the lower bound on the entire domain closure. -/
theorem error_lower {D : Domain} {a d R : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hR : 0<R)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    {x : ℂ} (hx : x∈closure D.region) :
    2*Real.log (1+a/R^2)≤error D a ξ x := by
  exact (lift_bounds D (defectData_continuous hd ha.le hsep)
    (fun z hz => ⟨defectData_lower ha hd hR (hsep z hz) (houter z hz),
      (defectData_bounds ha.le hd (hsep z hz)).2⟩) x hx).1

theorem error_pos {D : Domain} {a d R : ℝ} {ξ : ℂ}
    (ha : 0<a) (hd : 0<d) (hR : 0<R)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    {x : ℂ} (hx : x∈closure D.region) : 0<error D a ξ x := by
  have H : 0<2*Real.log (1+a/R^2) := by
    apply mul_pos (by norm_num)
    apply Real.log_pos
    have hq : 0<a/R^2 := div_pos ha (sq_pos_of_pos hR)
    linarith
  exact H.trans_le (error_lower ha hd hR hsep houter hx)

/-- At the physical center the regular harmonic factor cancels exactly;
the true positive boundary defect remains. -/
theorem potential_center_factor {D : Domain} {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    potential D δ ξ ξ=NonlinearCoefficient.potential δ ξ ξ*Real.exp (error D (δ^2) ξ ξ) := by
  rw [potential_eq_original,WeightedCorrectionData.coefficient_density (sq_pos_of_pos hδ)]
  rw [NonlinearCoefficient.potential,wholeBubble_density (sq_pos_of_pos hδ)]
  simp only [sub_self,zero_add]

/-- The true projected potential is strictly larger at the center at every
positive scale, even though the original weighted defect tends to zero. -/
theorem potential_center_gt {D : Domain} {δ d R : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hR : 0<R)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hξ : ξ∈closure D.region) :
    NonlinearCoefficient.potential δ ξ ξ<potential D δ ξ ξ := by
  rw [potential_center_factor hδ ξ]
  have he : 1<Real.exp (error D (δ^2) ξ ξ) :=
    Real.one_lt_exp_iff.mpr (error_pos (sq_pos_of_pos hδ) hd hR hsep houter hξ)
  have H := mul_lt_mul_of_pos_left he (NonlinearCoefficient.potential_pos δ ξ ξ)
  simpa only [mul_one] using H

/-- A genuine negative physical residual at the actual moving center. -/
theorem residual_center_neg {D : Domain} {δ d R : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hR : 0<R)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hξ : ξ∈D.region) : gelfandResidual D (δ^2) ξ ξ<0 := by
  rw [←potential_difference hδ hd hsep hξ]
  exact sub_neg.mpr (potential_center_gt hδ hd hR hsep houter (subset_closure hξ))

/-- Nonvanishing of the actual encoded defect is derived from geometry. -/
theorem defect_ne_zero {D : Domain} {δ d R r : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r) (hR : 0<R)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) :
    defect hδ hδ1 hd hr hsep houter hball≠0 := by
  intro H
  have hξ : ξ∈D.region := hball (mem_closedBall_self hr.le)
  have he := congrArg (fun f : Space D => f ⟨ξ,hξ⟩) H
  change defect hδ hδ1 hd hr hsep houter hball ⟨ξ,hξ⟩=0 at he
  rw [defect_apply] at he
  have hp := weight_positive (sq_pos_of_pos hδ) ξ ξ
  have hn := potential_center_gt hδ hd hR hsep houter (subset_closure hξ)
  have hz : sourceWeight (δ^2) ξ ξ*(NonlinearCoefficient.potential δ ξ ξ-potential D δ ξ ξ)<0 :=
    mul_neg_of_pos_of_neg hp (sub_neg.mpr hn)
  exact hz.ne he

end PDELibNextR23.ProjectedCoefficient
