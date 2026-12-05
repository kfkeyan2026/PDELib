import PDELibNextR45.Bubble.PhysicalCoefficients
import PDELibNextR24.Bubble.GelfandWeakEquation
import PDELibNextR36.Bubble.DomainJacobiBridge
import PDELibNextR40R.Bubble.PhysicalResponsePDE

/-!
# Exact original PDE interpretation of the moving nonlinear block

Original private PDELib R45 proofs by OpenAI Codex (contributor geometry_coeff_r45).
Actual physical coefficients are composed with the nonlinear map. Its zeros
are identified, in both directions, with the original Gelfand weak equation
and original three moment constraints. The true target multiplier source is
retained, with the established sign convention. No reduced zero is assumed.
Retain all inherited PDELib, Mathlib and DifferentialGeometry authors/notices.
Personal research only; no external publication or transmission.
-/
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR45.PhysicalEquation
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator
open PDELibNextR25.DomainContinuousExtension
open PDELibNextR26.JacobiOperator
open PDELibNextR28.BubbleMomentOperatorParameters (AdmissibleParameter)
open PDELibNextR28.BubbleMomentDomain (momentsZeroTrace)
open PDELibNextR29.SmoothBubbleSource (source sourceOperator)
open PDELibNextR36.DomainJacobiBridge
open PDELibNextR38.DetunedStability (expMap)
open PDELibNextR24.GelfandWeakEquation (WeakOn)
open PhysicalCoefficients

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

abbrev Parameter (D : Domain) := AdmissibleParameter D × ℝ

/-- The total continuous zero-Dirichlet field; the background is the genuine projection. -/
def total (D : Domain) (p : AdmissibleParameter D) (u : zeroTrace D) : zeroTrace D :=
  poissonZeroTrace D (PDELibNextR28.BubblePotentialParameters.potential D p.val.val)+u

theorem total_apply (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (u : zeroTrace D) (x : closure D.region) :
    (total D ⟨⟨(δ,ξ),hδ⟩,hball⟩ u:C(closure D.region,ℝ)) x=
      projected D (δ^2) ξ x+(u:C(closure D.region,ℝ)) x := by
  change background D (δ,ξ) x+(u:C(closure D.region,ℝ)) x=_
  rw [background_apply D hδ hd hsep]

/-- Exact potential equality used to insert the already proved actual inverse. -/
theorem coefficient_mul_exp_eq (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (ℓ : ℝ) (u : C(closure D.region,ℝ)) :
    coefficient D (δ,ξ) ℓ * expMap D u =
      ℓ • PDELibNextR40R.PhysicalResponsePDE.expTotal D hδ hd hsep u := by
  ext x
  simp only [ContinuousMap.mul_apply,coefficient_apply D hδ hd hsep,
    expMap,ContinuousMap.coe_mk,ContinuousMap.smul_apply,smul_eq_mul,
    PDELibNextR40R.PhysicalResponsePDE.expTotal_apply,Real.exp_add]
  ring

/-- The original weak Gelfand equation and the original weak zero-Dirichlet
Poisson formulation are exactly equivalent; only on-domain values enter tests. -/
theorem weakOn_iff_jacobi (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (ℓ : ℝ) (U : zeroTrace D) (a : Fin 3 → ℝ) (v : ℂ → ℝ)
    (hv : ∀ x : closure D.region, v x=(U:C(closure D.region,ℝ)) x) :
    WeakOn D.region v ℓ (fun x => -(∑j,a j*source hδ ξ j x)) ↔
      IsJacobiSolution D 0 (ℓ • expMap D (U:C(closure D.region,ℝ))+
        sourceOperator D hδ ξ a) (U:C(closure D.region,ℝ)) := by
  let F : C(closure D.region,ℝ) := ℓ • expMap D (U:C(closure D.region,ℝ))+
    sourceOperator D hδ ξ a
  have hc : ContinuousOn v D.region := by
    apply (extend D (U:C(closure D.region,ℝ))).continuous.continuousOn.congr
    intro x hx
    exact (hv ⟨x,subset_closure hx⟩).trans (extend_apply D _ ⟨x,subset_closure hx⟩).symm
  have hq : Continuous (fun x => -(∑j : Fin 3,a j*source hδ ξ j x)) :=
    (continuous_finsetSum _ (fun j _ => continuous_const.mul
      (PDELibNextR29.SmoothBubbleSource.source_continuous hδ ξ j))).neg
  have test (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcomp : HasCompactSupport φ)
      (hs : tsupport φ ⊆ D.region) :
      ((∫x : ℂ,extend D (U:C(closure D.region,ℝ)) x *
        PDELibNextR15.WeakRemovableBasic.adjoint (fun _=>0) φ x) =
          ∫x : ℂ,(-PDELibNextR25.DomainPoissonData.source D F x)*φ x) ↔
        ((∫x : ℂ,v x*Laplacian.laplacian φ x)+
          (∫x : ℂ,ℓ*Real.exp (v x)*φ x)=∫x : ℂ,(-(∑j,a j*source hδ ξ j x))*φ x) := by
    have hL : (∫x : ℂ,extend D (U:C(closure D.region,ℝ)) x *
        PDELibNextR15.WeakRemovableBasic.adjoint (fun _=>0) φ x)=
        ∫x : ℂ,v x*Laplacian.laplacian φ x := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [PDELibNextR15.WeakRemovableBasic.adjoint,zero_mul,add_zero]
      by_cases hx : x∈D.region
      · rw [extend_apply D _ ⟨x,subset_closure hx⟩,hv ⟨x,subset_closure hx⟩]
      · have hz : Laplacian.laplacian φ x=0 := image_eq_zero_of_notMem_tsupport
          (fun ht=>hx (hs (tsupport_laplacian_subset φ ht)))
        simp only [hz,mul_zero]
    have iN := PDELibNextR22.SmoothWeakEquation.pairing_integrable D.isOpen
      (g:=fun x=>ℓ*Real.exp (v x))
      (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hc))
      hφ.continuous hcomp hs
    have iQ := PDELibNextR22.SmoothWeakEquation.pairing_integrable D.isOpen
      hq.continuousOn hφ.continuous hcomp hs
    have hR : (∫x : ℂ,(-PDELibNextR25.DomainPoissonData.source D F x)*φ x)=
        -(∫x : ℂ,ℓ*Real.exp (v x)*φ x)+
        (∫x : ℂ,(-(∑j,a j*source hδ ξ j x))*φ x) := by
      calc
        _ = ∫x : ℂ, -(ℓ*Real.exp (v x)*φ x)+
            (-(∑j,a j*source hδ ξ j x))*φ x := by
          apply integral_congr_ae
          filter_upwards [] with x
          by_cases hx : φ x=0
          · simp [hx]
          · have hi := hs (subset_tsupport φ hx)
            rw [PDELibNextR25.DomainPoissonData.source_apply D F ⟨x,subset_closure hi⟩,
              hv ⟨x,subset_closure hi⟩]
            simp only [F,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
              expMap,ContinuousMap.coe_mk,PDELibNextR29.SmoothBubbleSource.sourceOperator_apply]
            ring
        _ = (∫x : ℂ, -(ℓ*Real.exp (v x)*φ x))+
            (∫x : ℂ, (-(∑j,a j*source hδ ξ j x))*φ x) := by
          simpa only [Pi.neg_apply] using integral_add iN.neg iQ
        _ = _ := by rw [integral_neg]
    rw [hL,hR]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    change PDELibNextR25.DomainPoissonWellPosed.IsSolution D (F+0*(U:C(closure D.region,ℝ)))
      (extend D (U:C(closure D.region,ℝ)))
    rw [zero_mul,add_zero]
    refine ⟨(extend D (U:C(closure D.region,ℝ))).continuous.continuousOn,?_,?_⟩
    · intro x hx
      rw [extend_apply D _ ⟨x,frontier_subset_closure hx⟩]
      exact congrArg (fun f : C(frontier D.region,ℝ) => f ⟨x,hx⟩) U.property
    · intro φ hφ hcomp hs
      exact (test φ hφ hcomp hs).mpr (h φ hφ hcomp hs)
  · intro h φ hφ hcomp hs
    have H := h.2.2 φ hφ hcomp hs
    simp only [zero_mul,add_zero] at H
    exact (test φ hφ hcomp hs).mp H

/-- Adding the actual Poisson background translates the correction source exactly. -/
theorem add_poisson_iff (D : Domain) (B F u : C(closure D.region,ℝ)) :
    IsJacobiSolution D 0 (F-B) u ↔
      IsJacobiSolution D 0 F (poisson D B+u) := by
  rw [isJacobiSolution_iff,isJacobiSolution_iff]
  simp only [jacobi_apply,potential_apply,zero_mul,map_zero,sub_zero,map_sub]
  rw [eq_sub_iff_add_eq,add_comm u]

end PDELibNextR45.PhysicalEquation
