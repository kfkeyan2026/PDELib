import PDELibNextR45.Bubble.PhysicalEquationCore
import PDELibNextR45.Bubble.NonlinearBlock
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

def parameter (D : Domain) (z : Parameter D) : NonlinearBlock.Parameter D :=
  (z.1,(coefficient D z.1.val.val z.2,
    PDELibNextR28.BubblePotentialParameters.potential D z.1.val.val))

theorem parameter_continuous (D : Domain) : Continuous (parameter D) :=
  continuous_fst.prodMk ((coefficient_continuous D).prodMk
    ((density_continuous D).comp continuous_fst))

/-- The actual total field varies continuously with geometry and correction. -/
theorem total_continuous (D : Domain) :
    Continuous (fun z : AdmissibleParameter D × zeroTrace D => total D z.1 z.2) :=
  ((poissonZeroTrace D).continuous.comp ((density_continuous D).comp
    continuous_fst)).add continuous_snd

/-- The field appearing in the original PDE has the actual zero boundary values. -/
theorem original_boundary (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (_hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (u : zeroTrace D) (y : ℂ) (hy : y∈frontier D.region) :
    projected D (δ^2) ξ y+zeroField D (u:C(closure D.region,ℝ)) y=0 := by
  have hu : (u:C(closure D.region,ℝ)) ⟨y,frontier_subset_closure hy⟩=0 :=
    congrArg (fun f : C(frontier D.region,ℝ) => f ⟨y,hy⟩) u.property
  rw [projected_boundary (sq_nonneg δ) hd hsep y hy,
    zeroField_on D _ ⟨y,frontier_subset_closure hy⟩,hu,add_zero]

/-- The semilinear correction source and the total original PDE source agree. -/
theorem correction_iff_total (D : Domain) (z : Parameter D)
    (u : zeroTrace D) (a : Fin 3 → ℝ) :
    IsJacobiSolution D 0
      ((parameter D z).2.1*expMap D (u:C(closure D.region,ℝ))-(parameter D z).2.2+
        sourceOperator D z.1.val.property z.1.val.val.2 a) (u:C(closure D.region,ℝ)) ↔
      IsJacobiSolution D 0
        (z.2 • expMap D (total D z.1 u:C(closure D.region,ℝ))+
          sourceOperator D z.1.val.property z.1.val.val.2 a)
        (total D z.1 u:C(closure D.region,ℝ)) := by
  have he : (parameter D z).2.1*expMap D (u:C(closure D.region,ℝ)) =
      z.2 • expMap D (total D z.1 u:C(closure D.region,ℝ)) := by
    ext x
    simp only [parameter,coefficient,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
      smul_eq_mul,expMap,ContinuousMap.coe_mk,total,Submodule.coe_add,
      poissonZeroTrace_coe,ContinuousMap.add_apply,background,Real.exp_add]
    ring
  rw [he,sub_add_eq_add_sub]
  exact add_poisson_iff D _ _ _

/-- The original PDE and original prescribed moments characterize the block equation. -/
theorem map_eq_iff_total (D : Domain) (z : Parameter D)
    (u : zeroTrace D) (a b : Fin 3 → ℝ) :
    NonlinearBlock.map D (parameter D z) (u,a)=(0,b) ↔
      IsJacobiSolution D 0
        (z.2 • expMap D (total D z.1 u:C(closure D.region,ℝ))+
          sourceOperator D z.1.val.property z.1.val.val.2 a)
        (total D z.1 u:C(closure D.region,ℝ)) ∧
      momentsZeroTrace D z.1.val.property z.1.val.val.2 z.1.property u=b := by
  rw [NonlinearBlock.map_eq_iff]
  exact and_congr (correction_iff_total D z u a) Iff.rfl

/-- Both directions retain the actual original bubble, physical exponential,
multiplier sources, and moment constraints. -/
theorem map_eq_iff_original (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
    (ℓ : ℝ) (u : zeroTrace D) (a b : Fin 3 → ℝ) :
    NonlinearBlock.map D (parameter D (⟨⟨(δ,ξ),hδ⟩,hball⟩,ℓ)) (u,a)=(0,b) ↔
      WeakOn D.region (fun x=>projected D (δ^2) ξ x+
        zeroField D (u:C(closure D.region,ℝ)) x) ℓ
        (fun x=>-(∑j,a j*source hδ ξ j x)) ∧
      momentsZeroTrace D hδ ξ hball u=b := by
  rw [map_eq_iff_total]
  refine and_congr ?_ Iff.rfl
  apply (weakOn_iff_jacobi D hδ ξ ℓ (total D ⟨⟨(δ,ξ),hδ⟩,hball⟩ u) a _ ?_).symm
  intro x
  rw [total_apply D hδ hd hsep hball,zeroField_on]

/-- Original physical weak PDE and original zero moments, without auxiliary inputs. -/
theorem map_zero_iff (D : Domain) (z : Parameter D) (x : NonlinearBlock.State D) :
    NonlinearBlock.map D (parameter D z) x=0 ↔
      WeakOn D.region (fun y=>projected D (z.1.val.val.1^2) z.1.val.val.2 y+
        zeroField D (x.1:C(closure D.region,ℝ)) y) z.2
        (fun y=>-(∑j,x.2 j*source z.1.val.property z.1.val.val.2 j y)) ∧
      momentsZeroTrace D z.1.val.property z.1.val.val.2 z.1.property x.1=0 := by
  have hd : 0<2*(z.1.val.val.1*Real.exp 1) :=
    mul_pos (by norm_num) (mul_pos z.1.val.property (Real.exp_pos _))
  exact map_eq_iff_original D z.1.val.property hd (admissible_separated D z.1)
    z.1.property z.2 x.1 x.2 0

/-- A zero yields the genuine total Poisson solution with the actual target Q. -/
theorem total_jacobi_of_map_zero (D : Domain) (z : Parameter D)
    (x : NonlinearBlock.State D) (hx : NonlinearBlock.map D (parameter D z) x=0) :
    IsJacobiSolution D 0
      (z.2 • expMap D (total D z.1 x.1:C(closure D.region,ℝ))+
        sourceOperator D z.1.val.property z.1.val.val.2 x.2)
      (total D z.1 x.1:C(closure D.region,ℝ)) :=
  ((map_eq_iff_total D z x.1 x.2 0).mp hx).1

end PDELibNextR45.PhysicalEquation
