import PDELibNextR37.Bubble.ComplementContraction
import PDELibNextR37.Bubble.ClosedExponential
import PDELibNextR36.Bubble.UniformComplementSolver

/-!
# Actual exponential correction on the original physical moment complement

Original private PDELib R37 proofs by OpenAI Codex (contributor fixedpoint_r37).
The nonlinear source is the explicit -E-E*w+A*(exp(w)-1-w). This intermediate
result exposes the actual linear solver bound and coefficient bounds; the final
geometric theorem proves them using the accepted physical R36 and R23 results.
All inherited authors and licenses retained. Personal research use only.
-/
noncomputable section
open Set Metric
namespace PDELibNextR37.ActualComplementCorrection
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR36.SourceNorm
open ComplementContraction

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- The physical continuous field underlying the original zero-trace and
three-moment-zero complement; its norm is the inherited physical sup norm. -/
abbrev field (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (u : Complement D hδ ξ hball) : C(closure D.region,ℝ) :=
  ((u:zeroTrace D):C(closure D.region,ℝ))

/-- The actual exponential correction and every multiplier are obtained by a
fixed point on the complete original complement. All smallness conditions are
proved scalar inequalities in the displayed constants, not target hypotheses. -/
theorem exists_correction_of_solver (D : Domain) {δ C q : ℝ}
    (hδ : 0<δ) (ξ : ℂ) (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (hC : 0<C) (hq : 0≤q) (hsmall : δ<smallScale C q)
    (S : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ))
    (hS : ∀f : C(closure D.region,ℝ),‖(S f).1‖+‖(S f).2‖≤C*sourceNorm D hδ ξ f)
    (E A : C(closure D.region,ℝ))
    (hE : sourceNorm D hδ ξ E≤q*δ) (hA : sourceNorm D hδ ξ A≤8+q*δ) :
    ∃ (w : Complement D hδ ξ hball) (c : Fin 3 → ℝ),
      ‖w‖≤radiusFactor C q*δ ∧
      (w,c)=S (ClosedExponential.source D E A (field D hδ ξ hball w)) ∧
      ‖w‖+‖c‖≤2*C*sourceNorm D hδ ξ E ∧
      ∀ (v : Complement D hδ ξ hball) (a : Fin 3 → ℝ),
        ‖v‖≤radiusFactor C q*δ →
        (v,a)=S (ClosedExponential.source D E A (field D hδ ξ hball v)) →
        (v,a)=(w,c) := by
  let θ := radiusFactor C q*δ
  obtain ⟨hθ,hθ1,hzero,hLip⟩ := smallScale_bounds hC hq hδ hsmall
  let L : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball :=
    (ContinuousLinearMap.fst ℝ (Complement D hδ ξ hball) (Fin 3 → ℝ)).comp S
  have hL (f : C(closure D.region,ℝ)) : ‖L f‖≤C*sourceNorm D hδ ξ f := by
    exact (le_add_of_nonneg_right (norm_nonneg (S f).2)).trans (hS f)
  let F : Complement D hδ ξ hball → Complement D hδ ξ hball :=
    fun u=>L (ClosedExponential.source D E A (field D hδ ξ hball u))
  have hf0 : F 0=L (-E) := by simp only [F,field,ZeroMemClass.coe_zero,ClosedExponential.source_zero]
  have hF0 : ‖F 0‖≤C*sourceNorm D hδ ξ E := by
    rw [hf0]
    simpa only [sourceNorm_neg] using hL (-E)
  have hF0θ : ‖F 0‖≤θ/2 := hF0.trans
    ((mul_le_mul_of_nonneg_left hE hC.le).trans (by simpa only [mul_assoc] using hzero))
  have hdiff (u v : Complement D hδ ξ hball) (hu : ‖u‖≤θ) (hv : ‖v‖≤θ) :
      C*sourceNorm D hδ ξ
        (ClosedExponential.source D E A (field D hδ ξ hball u)-
          ClosedExponential.source D E A (field D hδ ξ hball v))≤(1/2:ℝ)*‖u-v‖ := by
    have H := ClosedExponential.source_difference_of_bounds D hδ ξ E A hE hA hθ.le hθ1
      (field D hδ ξ hball u) (field D hδ ξ hball v) hu hv
    apply (mul_le_mul_of_nonneg_left H hC.le).trans
    calc
      _ = (C*(q*δ+(8+q*δ)*Real.exp 1*θ))*‖u-v‖ := by
        change C*((q*δ+(8+q*δ)*Real.exp 1*θ)*‖u-v‖)=_
        ring
      _ ≤ (1/2:ℝ)*‖u-v‖ := mul_le_mul_of_nonneg_right hLip (norm_nonneg _)
  have hFdiff (u v : Complement D hδ ξ hball) (hu : ‖u‖≤θ) (hv : ‖v‖≤θ) :
      ‖F u-F v‖≤(1/2:ℝ)*‖u-v‖ := by
    dsimp only [F]
    rw [←map_sub]
    exact (hL _).trans (hdiff u v hu hv)
  obtain ⟨w,hw,Hw,hwn,hunique⟩ := exists_unique_fixedPoint F hθ.le hF0θ hFdiff
  let c := (S (ClosedExponential.source D E A (field D hδ ξ hball w))).2
  have hp : (w,c)=S (ClosedExponential.source D E A (field D hδ ξ hball w)) := by
    exact Prod.ext Hw rfl
  have hwnE : ‖w‖≤2*C*sourceNorm D hδ ξ E := by
    calc
      ‖w‖ ≤ 2*‖F 0‖ := hwn
      _ ≤ 2*(C*sourceNorm D hδ ξ E) := mul_le_mul_of_nonneg_left hF0 (by norm_num)
      _ = _ := by ring
  refine ⟨w,c,hw,hp,?_,?_⟩
  · have HS := hS (ClosedExponential.source D E A (field D hδ ξ hball w))
    rw [←hp] at HS
    have HN := sourceNorm_add_le D hδ ξ
      (ClosedExponential.source D E A (field D hδ ξ hball w)-
        ClosedExponential.source D E A (field D hδ ξ hball 0))
      (ClosedExponential.source D E A (field D hδ ξ hball 0))
    rw [sub_add_cancel] at HN
    have HN' := mul_le_mul_of_nonneg_left HN hC.le
    have HD := hdiff w 0 hw (by simpa using hθ.le)
    simp only [sub_zero] at HD
    simp only [field,ZeroMemClass.coe_zero,ClosedExponential.source_zero,sourceNorm_neg] at HN' HD
    nlinarith
  · intro v a hv H
    have hvF : v=F v := congrArg Prod.fst H
    have hveq : v=w := hunique v hv hvF
    subst v
    exact H.trans hp.symm

end PDELibNextR37.ActualComplementCorrection
