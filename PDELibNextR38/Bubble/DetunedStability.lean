import PDELibNextR38.Bubble.DetunedData
import PDELibNextR37.Bubble.ActualComplementCorrection

/-!
# Stability with respect to the actual logarithmic load

Original private PDELib R38 proofs by OpenAI Codex /root.
The parameter difference is the exact physical exponential coefficient times
exp(u). The resulting fixed-point comparison controls both the original state
and its three real multipliers. The final geometric family discharges the
intermediate solver and coefficient estimates. Inherited authors and licenses
retained. Personal research use only; no external publication or transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR38.DetunedStability
open PDELibNextR7.MovingProjection
open PDELibNextR36.SourceNorm
open PDELibNextR37.ComplementContraction
open PDELibNextR37.ActualComplementCorrection
open PDELibNextR29.SmoothAugmentedJacobi (Complement)

def expMap (D : Domain) (u : C(closure D.region,ℝ)) : C(closure D.region,ℝ) :=
  ⟨fun x=>Real.exp (u x),Real.continuous_exp.comp u.continuous⟩

theorem expMap_norm (D : Domain) (u : C(closure D.region,ℝ)) (hu : ‖u‖≤1) :
    ‖expMap D u‖≤Real.exp 1 := by
  apply (ContinuousMap.norm_le _ (Real.exp_pos 1).le).mpr
  intro x
  have hx : |u x|≤‖u‖ := by simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm x
  simpa only [expMap,ContinuousMap.coe_mk,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using
    Real.exp_le_exp.mpr ((le_abs_self (u x)).trans (hx.trans hu))

theorem exp_difference {σ τ : ℝ} (hσ : |σ|≤1) (hτ : |τ|≤1) :
    |Real.exp σ-Real.exp τ|≤Real.exp 1*|σ-τ| := by
  have H := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=Real.exp) (f':=Real.exp) (s:=Icc (-1:ℝ) 1)
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx => by simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos x)] using
      Real.exp_le_exp.mpr hx.2) (x:=τ) (y:=σ) (abs_le.mp hτ) (abs_le.mp hσ)
  simpa only [Real.norm_eq_abs] using H

theorem source_parameter_difference (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ τ : ℝ)
    (u : C(closure D.region,ℝ)) :
    DetunedData.source D hδ hd hsep σ u-DetunedData.source D hδ hd hsep τ u=
      (Real.exp σ-Real.exp τ) •
        (PDELibNextR37.ClosedProjectedData.coefficientMap D hδ hd hsep*expMap D u) := by
  ext x
  simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
    smul_eq_mul,DetunedData.source_apply,DetunedData.defectMap,DetunedData.coefficientMap,
    expMap,ContinuousMap.coe_mk]
  ring

theorem source_parameter_bound (D : Domain) {δ d a σ τ : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (hA : sourceNorm D hδ ξ
      (PDELibNextR37.ClosedProjectedData.coefficientMap D hδ hd hsep)≤a)
    (hσ : |σ|≤1) (hτ : |τ|≤1)
    (u : C(closure D.region,ℝ)) (hu : ‖u‖≤1) :
    sourceNorm D hδ ξ
      (DetunedData.source D hδ hd hsep σ u-DetunedData.source D hδ hd hsep τ u)
      ≤a*(Real.exp 1)^2*|σ-τ| := by
  have ha : 0≤a := (sourceNorm_nonneg D hδ ξ _).trans hA
  rw [source_parameter_difference,sourceNorm_smul]
  have hp := PDELibNextR37.ClosedExponential.sourceNorm_mul_le D hδ ξ
    (PDELibNextR37.ClosedProjectedData.coefficientMap D hδ hd hsep) (expMap D u)
  have hb : sourceNorm D hδ ξ
      (PDELibNextR37.ClosedProjectedData.coefficientMap D hδ hd hsep*expMap D u)≤a*Real.exp 1 :=
    hp.trans (mul_le_mul hA (expMap_norm D u hu) (norm_nonneg _) ha)
  calc
    _ ≤ (Real.exp 1*|σ-τ|)*(a*Real.exp 1) :=
      mul_le_mul (exp_difference hσ hτ) hb (sourceNorm_nonneg D hδ ξ _)
        (by positivity)
    _ = _ := by ring

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- Actual shared-solver comparison. Its target joint estimate is derived from
the proved physical source difference and the contraction constants. -/
theorem joint_difference_of_solver (D : Domain) {δ d C q a σ τ : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (hC : 0<C) (hq : 0≤q) (hsmall : δ<smallScale C q)
    (S : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hS : ∀f : C(closure D.region,ℝ),‖(S f).1‖+‖(S f).2‖≤C*sourceNorm D hδ ξ f)
    (hE : sourceNorm D hδ ξ (DetunedData.defectMap D hδ hd hsep σ)≤q*δ)
    (hA : sourceNorm D hδ ξ (DetunedData.coefficientMap D hδ hd hsep σ)≤8+q*δ)
    (hbase : sourceNorm D hδ ξ
      (PDELibNextR37.ClosedProjectedData.coefficientMap D hδ hd hsep)≤a)
    (hσ : |σ|≤1) (hτ : |τ|≤1)
    (w v : Complement D hδ ξ hball) (c b : Fin 3 → ℝ)
    (hw : ‖w‖≤radiusFactor C q*δ) (hv : ‖v‖≤radiusFactor C q*δ)
    (Hw : (w,c)=S (DetunedData.source D hδ hd hsep σ (field D hδ ξ hball w)))
    (Hv : (v,b)=S (DetunedData.source D hδ hd hsep τ (field D hδ ξ hball v))) :
    ‖w-v‖+‖c-b‖≤2*C*a*(Real.exp 1)^2*|σ-τ| := by
  obtain ⟨hθ,hθ1,_hz,hLip⟩ := smallScale_bounds hC hq hδ hsmall
  have hstate := PDELibNextR37.ClosedExponential.source_difference_of_bounds D hδ ξ
    (DetunedData.defectMap D hδ hd hsep σ) (DetunedData.coefficientMap D hδ hd hsep σ)
    hE hA hθ.le hθ1 (field D hδ ξ hball w) (field D hδ ξ hball v) hw hv
  have hs : C*sourceNorm D hδ ξ
      (DetunedData.source D hδ hd hsep σ (field D hδ ξ hball w)-
        DetunedData.source D hδ hd hsep σ (field D hδ ξ hball v))≤(1/2:ℝ)*‖w-v‖ := by
    apply (mul_le_mul_of_nonneg_left hstate hC.le).trans
    calc
      _ = (C*(q*δ+(8+q*δ)*Real.exp 1*(radiusFactor C q*δ)))*‖w-v‖ := by
        change C*((q*δ+(8+q*δ)*Real.exp 1*(radiusFactor C q*δ))*‖w-v‖)=_
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLip (norm_nonneg _)
  have hp := source_parameter_bound D hδ hd hsep hbase hσ hτ
    (field D hδ ξ hball v) (hv.trans hθ1)
  have hsum := sourceNorm_add_le D hδ ξ
    (DetunedData.source D hδ hd hsep σ (field D hδ ξ hball w)-
      DetunedData.source D hδ hd hsep σ (field D hδ ξ hball v))
    (DetunedData.source D hδ hd hsep σ (field D hδ ξ hball v)-
      DetunedData.source D hδ hd hsep τ (field D hδ ξ hball v))
  rw [sub_add_sub_cancel] at hsum
  have H := hS (DetunedData.source D hδ hd hsep σ (field D hδ ξ hball w)-
    DetunedData.source D hδ hd hsep τ (field D hδ ξ hball v))
  rw [map_sub,←Hw,←Hv] at H
  have Hsum := mul_le_mul_of_nonneg_left hsum hC.le
  have Hp := mul_le_mul_of_nonneg_left hp hC.le
  change ‖w-v‖+‖c-b‖≤_ at H
  have hn := norm_nonneg (c-b)
  nlinarith

end PDELibNextR38.DetunedStability
