import PDELibNextR10.Coupled.NonlinearDirichlet
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Positive classical nonlinear Dirichlet solutions near a vanishing background

Original private PDELib R10 proofs, 2026. This file closes the fixed-interval
perturbation benchmark using the constructed Green inverse and contraction.
The residual is a genuine arbitrary weighted spatial source. Its smallness is
explicit. The total solutions are C², positive inside and zero at both endpoints.
A nonzero parameter family is supported for every prescribed weighted source.
There is no claim of concentration, parameter-dependent domains, or a general
strongly-indefinite inverse. Mathlib calculus and the preceding attributed
PDELib construction are reused.
-/
noncomputable section
open Real Set
open scoped ContDiff
namespace PDELibNextR10.Coupled.NonlinearBranch
open PDELibNextR8.Coupled.SpatialWeight
open PDELibNextR9.Coupled
open IntervalGreen (Interval background)
open CoupledDirichlet
open NonlinearDirichlet

/-- A continuous source yields a true global C² representative of the
one-dimensional Green formula, including across the two endpoints. -/
theorem green_contDiff {f : ℝ → ℝ} (hf : Continuous f) :
    ContDiff ℝ 2 (IntervalGreen.green f) := by
  have D : Differentiable ℝ (IntervalGreen.green f) :=
    fun x => (IntervalGreen.green_deriv hf x).differentiableAt
  have E : deriv (IntervalGreen.green f)=IntervalGreen.slope f :=
    funext fun x => (IntervalGreen.green_deriv hf x).deriv
  have DD : Differentiable ℝ (IntervalGreen.slope f) :=
    fun x => (IntervalGreen.slope_deriv hf x).differentiableAt
  have EE : deriv (IntervalGreen.slope f)=fun x => -f x :=
    funext fun x => (IntervalGreen.slope_deriv hf x).deriv
  have C : ContDiff ℝ 1 (IntervalGreen.slope f) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨DD,?_⟩
    rw [EE]
    exact hf.neg
  change ContDiff ℝ ((1:ℕ∞ω)+1) (IntervalGreen.green f)
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨D,by simp,?_⟩
  rw [E]
  exact C

theorem total_contDiff {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (u : Fields) (hu : ‖u‖≤1/2) :
    ContDiff ℝ 2 (totalFunction hp hq hp2 hq2 F u hu).1 ∧
    ContDiff ℝ 2 (totalFunction hp hq hp2 hq2 F u hu).2 := by
  have B : ContDiff ℝ 2 backgroundFunction := by unfold backgroundFunction; fun_prop
  constructor
  · exact B.add (green_contDiff (WeightedDirichlet.boundedExtension hp _).continuous)
  · exact B.add (green_contDiff (WeightedDirichlet.boundedExtension hq _).continuous)

/-- This predicate contains only regularity, actual boundary values, positivity
and the two actual nonlinear equations; no inverse or fixed point is hidden. -/
def IsSolution (p q : ℝ) (F : Sources p q) (v : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  ContDiff ℝ 2 v.1 ∧ ContDiff ℝ 2 v.2 ∧
  v.1 0=0 ∧ v.1 1=0 ∧ v.2 0=0 ∧ v.2 1=0 ∧
  ∀ x : Interval, 0<v.1 x ∧ 0<v.2 x ∧
    -deriv (deriv v.1) x=(v.2 x)^p+(2-(background.value x)^p)+value F.1 x ∧
    -deriv (deriv v.2) x=(v.1 x)^q+(2-(background.value x)^q)+value F.2 x

theorem total_isSolution {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (u : Fields) (hu : ‖u‖≤radius p q)
    (H : u=inverse hp hq hp2 hq2 F+remainderSolve hp hq hp2 hq2 u (hu.trans (radius_half p q))) :
    IsSolution p q F (totalFunction hp hq hp2 hq2 F u (hu.trans (radius_half p q))) := by
  have C := total_contDiff hp hq hp2 hq2 F u (hu.trans (radius_half p q))
  have T := total_traces hp hq hp2 hq2 F u (hu.trans (radius_half p q))
  refine ⟨C.1,C.2,T.1,T.2.1,T.2.2.1,T.2.2.2,?_⟩
  intro x
  have P := total_positive hp hq hp2 hq2 F u hu H x
  have E := total_equations hp hq hp2 hq2 F u hu H x
  exact ⟨P.1,P.2,E.1,E.2⟩

/-- An end-to-end nonlinear existence result for arbitrary small physical
spatial residuals. The pointwise errors respect the vanishing boundary weight. -/
theorem exists_positive_solution {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (hF : ‖F‖≤gap p q*radius p q/2) :
    ∃ v : (ℝ → ℝ) × (ℝ → ℝ), IsSolution p q F v ∧
      ∀ x : Interval,
        |v.1 x-background.value x|≤background.value x*(2*‖F‖/gap p q) ∧
        |v.2 x-background.value x|≤background.value x*(2*‖F‖/gap p q) := by
  obtain ⟨u,hu,H,_⟩ := exists_unique_correction hp hq hp2 hq2 F hF
  refine ⟨totalFunction hp hq hp2 hq2 F u (hu.trans (radius_half p q)),
    total_isSolution hp hq hp2 hq2 F u hu H,?_⟩
  intro x
  have P := correction_physical hp hq hp2 hq2 F u hu H x
  have B := correction_bound hp hq hp2 hq2 F u hu H
  change |(background.value x+(correctionFunction hp hq hp2 hq2 F u _).1 x)-background.value x|≤_ ∧
    |(background.value x+(correctionFunction hp hq hp2 hq2 F u _).2 x)-background.value x|≤_
  rw [add_sub_cancel_left,add_sub_cancel_left,←P.1,←P.2]
  constructor
  · exact (pointwise_bound u.1 x).trans (mul_le_mul_of_nonneg_left ((norm_fst_le u).trans B) (background.positive x).le)
  · exact (pointwise_bound u.2 x).trans (mul_le_mul_of_nonneg_left ((norm_snd_le u).trans B) (background.positive x).le)

/-- Explicit admissible parameter size for each prescribed physical source. -/
def parameterRadius {p q : ℝ} (F : Sources p q) : ℝ :=
  gap p q*radius p q/(2*(‖F‖+1))

theorem parameterRadius_pos {p q : ℝ} (hp2 : p<2) (hq2 : q<2) (F : Sources p q) :
    0<parameterRadius F := by
  have G := gap_pos hp2 hq2
  have R := radius_pos hp2 hq2
  unfold parameterRadius
  positivity

theorem scaled_source_small {p q ε : ℝ} (F : Sources p q)
    (hε : |ε|≤parameterRadius F) : ‖ε • F‖≤gap p q*radius p q/2 := by
  have A := (le_div_iff₀ (by positivity : 0<2*(‖F‖+1))).mp hε
  rw [norm_smul,Real.norm_eq_abs]
  change |ε| *(2*(‖F‖+1))≤gap p q*radius p q at A
  nlinarith [abs_nonneg ε]

/-- Genuine parameterized nonlinear solutions, with every sufficiently small
nonzero parameter allowed and physical first-order error control. -/
theorem exists_parameter_solutions {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) :
    ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ ε : ℝ, |ε|≤ε₀ →
      ∃ v : (ℝ → ℝ) × (ℝ → ℝ), IsSolution p q (ε • F) v ∧
        ∀ x : Interval,
          |v.1 x-background.value x|≤background.value x*(2*|ε| *‖F‖/gap p q) ∧
          |v.2 x-background.value x|≤background.value x*(2*|ε| *‖F‖/gap p q) := by
  refine ⟨parameterRadius F,parameterRadius_pos hp2 hq2 F,?_⟩
  intro ε hε
  obtain ⟨v,hv,H⟩ := exists_positive_solution hp hq hp2 hq2 (ε • F)
    (scaled_source_small F hε)
  refine ⟨v,hv,?_⟩
  intro x
  simpa only [norm_smul,Real.norm_eq_abs,mul_assoc] using H x

/-- Quantitative dependence of actual fixed points on the unprocessed source. -/
theorem correction_stability {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F G : Sources p q) (u v : Fields) (hu : ‖u‖≤radius p q) (hv : ‖v‖≤radius p q)
    (Hu : u=inverse hp hq hp2 hq2 F+remainderSolve hp hq hp2 hq2 u (hu.trans (radius_half p q)))
    (Hv : v=inverse hp hq hp2 hq2 G+remainderSolve hp hq hp2 hq2 v (hv.trans (radius_half p q))) :
    ‖u-v‖≤2*‖F-G‖/gap p q := by
  have E : u-v=inverse hp hq hp2 hq2 (F-G)+
      (remainderSolve hp hq hp2 hq2 u (hu.trans (radius_half p q))-
       remainderSolve hp hq hp2 hq2 v (hv.trans (radius_half p q))) := by
    calc
      u-v = (inverse hp hq hp2 hq2 F+remainderSolve hp hq hp2 hq2 u (hu.trans (radius_half p q)))-
          (inverse hp hq hp2 hq2 G+remainderSolve hp hq hp2 hq2 v (hv.trans (radius_half p q))) := congrArg₂ (·-·) Hu Hv
      _ = _ := by rw [map_sub]; abel
  have B := remainderSolve_difference hp hq hp2 hq2 (radius_pos hp2 hq2).le
    (radius_half p q) u v hu hv
  have C : ‖remainderSolve hp hq hp2 hq2 u (hu.trans (radius_half p q))-
       remainderSolve hp hq hp2 hq2 v (hv.trans (radius_half p q))‖≤(1/2)*‖u-v‖ := by
    calc
      _ ≤ (remainderConstant p q*radius p q*‖u-v‖)/gap p q := B
      _ = (remainderConstant p q*radius p q/gap p q)*‖u-v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (radius_small hp2 hq2) (norm_nonneg _)
  have N := (norm_add_le _ _).trans (add_le_add (inverse_bound hp hq hp2 hq2 (F-G)) C)
  rw [←E] at N
  change ‖u-v‖≤‖F-G‖/gap p q+(1/2)*‖u-v‖ at N
  calc
    _ ≤ 2*(‖F-G‖/gap p q) := by linarith
    _ = _ := by ring

/-- A specified solution map, selected from the unique contraction fixed point. -/
def chosenCorrection {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (hF : ‖F‖≤gap p q*radius p q/2) : Fields :=
  Classical.choose (exists_unique_correction hp hq hp2 hq2 F hF)

theorem chosenCorrection_mem {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (hF : ‖F‖≤gap p q*radius p q/2) :
    ‖chosenCorrection hp hq hp2 hq2 F hF‖≤radius p q := by
  obtain ⟨hu,_⟩ := Classical.choose_spec (exists_unique_correction hp hq hp2 hq2 F hF)
  exact hu

theorem chosenCorrection_fixed {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (hF : ‖F‖≤gap p q*radius p q/2) :
    chosenCorrection hp hq hp2 hq2 F hF=inverse hp hq hp2 hq2 F+
      remainderSolve hp hq hp2 hq2 (chosenCorrection hp hq hp2 hq2 F hF)
        ((chosenCorrection_mem hp hq hp2 hq2 F hF).trans (radius_half p q)) := by
  obtain ⟨hu,H,_⟩ := Classical.choose_spec (exists_unique_correction hp hq hp2 hq2 F hF)
  exact H

theorem chosenCorrection_lipschitz {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F G : Sources p q) (hF : ‖F‖≤gap p q*radius p q/2) (hG : ‖G‖≤gap p q*radius p q/2) :
    ‖chosenCorrection hp hq hp2 hq2 F hF-chosenCorrection hp hq hp2 hq2 G hG‖≤
      2*‖F-G‖/gap p q :=
  correction_stability hp hq hp2 hq2 F G _ _
    (chosenCorrection_mem hp hq hp2 hq2 F hF) (chosenCorrection_mem hp hq hp2 hq2 G hG)
    (chosenCorrection_fixed hp hq hp2 hq2 F hF) (chosenCorrection_fixed hp hq hp2 hq2 G hG)

/-- A single chosen actual positive solution for each admissible source. -/
def chosenTotal {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (hF : ‖F‖≤gap p q*radius p q/2) : (ℝ → ℝ) × (ℝ → ℝ) :=
  totalFunction hp hq hp2 hq2 F (chosenCorrection hp hq hp2 hq2 F hF)
    ((chosenCorrection_mem hp hq hp2 hq2 F hF).trans (radius_half p q))

theorem chosenTotal_isSolution {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (hF : ‖F‖≤gap p q*radius p q/2) :
    IsSolution p q F (chosenTotal hp hq hp2 hq2 F hF) :=
  total_isSolution hp hq hp2 hq2 F _ (chosenCorrection_mem hp hq hp2 hq2 F hF)
    (chosenCorrection_fixed hp hq hp2 hq2 F hF)

def parameterBranch {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (ε : ℝ) (hε : |ε|≤parameterRadius F) : Fields :=
  chosenCorrection hp hq hp2 hq2 (ε • F) (scaled_source_small F hε)

/-- The constructed branch is Lipschitz in its real parameter, in the actual
boundary-relative correction norm. -/
theorem parameterBranch_lipschitz {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (ε η : ℝ) (hε : |ε|≤parameterRadius F) (hη : |η|≤parameterRadius F) :
    ‖parameterBranch hp hq hp2 hq2 F ε hε-parameterBranch hp hq hp2 hq2 F η hη‖≤
      2*|ε-η| *‖F‖/gap p q := by
  have H := chosenCorrection_lipschitz hp hq hp2 hq2 (ε • F) (η • F)
    (scaled_source_small F hε) (scaled_source_small F hη)
  simpa only [parameterBranch,←sub_smul,norm_smul,Real.norm_eq_abs,mul_assoc] using H

/-- The first-order coefficient is the actual singular elliptic inverse, and
the remainder is bounded quadratically in the original parameter. -/
theorem parameterBranch_linear_error {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (ε : ℝ) (hε : |ε|≤parameterRadius F) :
    ‖parameterBranch hp hq hp2 hq2 F ε hε-ε • inverse hp hq hp2 hq2 F‖≤
      remainderConstant p q*(2*|ε| *‖F‖/gap p q)^2/gap p q := by
  have H := linear_error hp hq hp2 hq2 (ε • F) _
    (chosenCorrection_mem hp hq hp2 hq2 (ε • F) (scaled_source_small F hε))
    (chosenCorrection_fixed hp hq hp2 hq2 (ε • F) (scaled_source_small F hε))
  simpa only [parameterBranch,map_smul,norm_smul,Real.norm_eq_abs,mul_assoc] using H

/-- The selected physical solution family, with parameter-dependent forcing. -/
def parameterSolution {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (ε : ℝ) (hε : |ε|≤parameterRadius F) : (ℝ → ℝ) × (ℝ → ℝ) :=
  chosenTotal hp hq hp2 hq2 (ε • F) (scaled_source_small F hε)

theorem parameterSolution_isSolution {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (ε : ℝ) (hε : |ε|≤parameterRadius F) :
    IsSolution p q (ε • F) (parameterSolution hp hq hp2 hq2 F ε hε) :=
  chosenTotal_isSolution hp hq hp2 hq2 (ε • F) (scaled_source_small F hε)

theorem parameterSolution_physical {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (ε : ℝ) (hε : |ε|≤parameterRadius F) (x : Interval) :
    (parameterSolution hp hq hp2 hq2 F ε hε).1 x =
      background.value x+value (parameterBranch hp hq hp2 hq2 F ε hε).1 x ∧
    (parameterSolution hp hq hp2 hq2 F ε hε).2 x =
      background.value x+value (parameterBranch hp hq hp2 hq2 F ε hε).2 x := by
  have P := correction_physical hp hq hp2 hq2 (ε • F) _
    (chosenCorrection_mem hp hq hp2 hq2 (ε • F) (scaled_source_small F hε))
    (chosenCorrection_fixed hp hq hp2 hq2 (ε • F) (scaled_source_small F hε)) x
  constructor
  · exact congrArg (background.value x+·) P.1.symm
  · exact congrArg (background.value x+·) P.2.symm

/-- The actual classical solution values vary Lipschitz-continuously, with an
estimate that vanishes at the boundary with the prescribed background. -/
theorem parameterSolution_lipschitz {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (ε η : ℝ) (hε : |ε|≤parameterRadius F) (hη : |η|≤parameterRadius F)
    (x : Interval) :
    |(parameterSolution hp hq hp2 hq2 F ε hε).1 x-
       (parameterSolution hp hq hp2 hq2 F η hη).1 x| ≤
      background.value x*(2*|ε-η| * ‖F‖/gap p q) ∧
    |(parameterSolution hp hq hp2 hq2 F ε hε).2 x-
       (parameterSolution hp hq hp2 hq2 F η hη).2 x| ≤
      background.value x*(2*|ε-η| * ‖F‖/gap p q) := by
  have E := parameterSolution_physical hp hq hp2 hq2 F ε hε x
  have H := parameterSolution_physical hp hq hp2 hq2 F η hη x
  have L := parameterBranch_lipschitz hp hq hp2 hq2 F ε η hε hη
  rw [E.1,E.2,H.1,H.2,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  constructor
  · exact (pointwise_bound ((parameterBranch hp hq hp2 hq2 F ε hε-
      parameterBranch hp hq hp2 hq2 F η hη).1) x).trans
      (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans L) (background.positive x).le)
  · exact (pointwise_bound ((parameterBranch hp hq hp2 hq2 F ε hε-
      parameterBranch hp hq hp2 hq2 F η hη).2) x).trans
      (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans L) (background.positive x).le)

/-- The constructed correction branch passes through the exact background. -/
theorem parameterBranch_zero {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp2 : p<2) (hq2 : q<2)
    (F : Sources p q) (h0 : |(0:ℝ)|≤parameterRadius F) :
    parameterBranch hp hq hp2 hq2 F 0 h0=0 := by
  have H := parameterBranch_linear_error hp hq hp2 hq2 F 0 h0
  simpa only [abs_zero,mul_zero,zero_mul,zero_div,zero_pow (by norm_num : (2:ℕ)≠0),zero_smul,
    sub_zero,norm_le_zero_iff] using H

end PDELibNextR10.Coupled.NonlinearBranch
