import PDELibNextR18.Bubble.ZeroExtension
import PDELibNextR18.Bubble.NonlinearCoefficient
import PDELibNextR17.Bubble.ComplementSolver

/-!
# Actual small exponential corrections for the constructed local augmented solver

Original private PDELib R18 proofs by OpenAI Codex /nonlinear_r18.
The operator below is the actual R16 Green solver, with its R17 zero-trace
three-moment range, followed by the R18 continuous zero extension. No inverse
is supplied as an assumption. The R7 exponential contraction theorem is reused
with the sign appropriate to Δ + exp(wholeBubble). Uniqueness here is uniqueness
of the displayed fixed point, not uniqueness among all weak PDE solutions.
The physical equation is local and retains three actual correction multipliers.
Inherited authorship and personal research-use restrictions remain applicable.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR18.NonlinearCorrection
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8.WeightedSource
open PDELibNextR7.Nonlinear.Exponential
open PDELibNextR17
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16.FullLinear (inverseConstant inverseConstant_nonneg)

/-- The actual local solver, continuously extended by zero outside its disk. -/
def operator (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T) :
    Space D →L[ℝ] Space D :=
  (ZeroExtension.operator D δ T ξ).comp (ComplementSolver.dirichletOperator D hδ ξ hball hr hT)

theorem operator_norm (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T) :
    ‖operator D hδ ξ hball hr hT‖≤ inverseConstant := by
  apply ContinuousLinearMap.opNorm_le_bound _ inverseConstant_nonneg
  intro S
  change ‖ZeroExtension.operator D δ T ξ
    (ComplementSolver.dirichletOperator D hδ ξ hball hr hT S)‖≤_
  have H := (ZeroExtension.operator D δ T ξ).le_of_opNorm_le
    (ZeroExtension.operator_norm D δ T ξ)
    (ComplementSolver.dirichletOperator D hδ ξ hball hr hT S)
  rw [one_mul] at H
  change ‖ZeroExtension.operator D δ T ξ
    (ComplementSolver.dirichletOperator D hδ ξ hball hr hT S)‖≤_
  exact H.trans ((PDELibNextR16.FullLinear.solutionOperator D hδ ξ hball hr hT).le_of_opNorm_le
    (PDELibNextR16.FullLinear.solutionOperator_norm D hδ ξ hball hr hT) S)

/-- The source acted on by the actual solver, with the nonlinear sign explicit. -/
def source (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S u : Space D) (hu : ‖u‖≤1) : Space D :=
  S+NonlinearCoefficient.nonlinear D hδ ξ u hu

@[simp] theorem source_apply (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S u : Space D) (hu : ‖u‖≤1) (x : D.region) :
    source D hδ ξ S u hu x=S x-
      PDELibNextR7.MovingProjection.sourceWeight (δ^2) ξ x*
        NonlinearCoefficient.potential δ ξ x*remainder (u x) := by
  simp [source,NonlinearCoefficient.nonlinear_apply,sub_eq_add_neg]

@[simp] theorem source_zero (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : Space D) (hzero : ‖(0 : Space D)‖≤1) : source D hδ ξ S 0 hzero=S := by
  simp [source]

theorem source_decode (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S u : Space D) (hu : ‖u‖≤1) (x : D.region) :
    decode D (δ^2) ξ (source D hδ ξ S u hu) x=decode D (δ^2) ξ S x-
      NonlinearCoefficient.potential δ ξ x*(Real.exp (u x)-1-u x) := by
  unfold decode
  rw [source_apply,sub_div]
  unfold remainder
  field_simp [(weight_positive (sq_pos_of_pos hδ) ξ x).ne']

/-- The actual element of the closed Dirichlet three-moment kernel. -/
def kernelValue (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1) :
    DirichletComplement.kernel hδ ξ (ComplementSolver.outer_ge_two hT) :=
  ComplementSolver.solutionOperator D hδ ξ hball hr hT (source D hδ ξ S u hu)

theorem fixedpoint_extension (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1)
    (H : u=operator D hδ ξ hball hr hT (source D hδ ξ S u hu)) :
    u=ZeroExtension.operator D δ T ξ
      (kernelValue D hδ ξ hball hr hT S u hu : DirichletSpace.Space δ T ξ) := H

theorem fixedpoint_on (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1)
    (H : u=operator D hδ ξ hball hr hT (source D hδ ξ S u hu))
    (x : D.region) (hx : (x:ℂ)∈closedBall ξ (δ*Real.exp T)) :
    u x=PDELibNextR16.FullLinear.fullField D hδ ξ T (source D hδ ξ S u hu) hball x := by
  exact (congrArg (fun v : Space D => v x)
    (fixedpoint_extension D hδ ξ hball hr hT S u hu H)).trans
    (ZeroExtension.operator_apply_on D δ T ξ _ x hx)

theorem fixedpoint_off (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1)
    (H : u=operator D hδ ξ hball hr hT (source D hδ ξ S u hu))
    (x : D.region) (hx : (x:ℂ)∉closedBall ξ (δ*Real.exp T)) : u x=0 := by
  rw [fixedpoint_extension D hδ ξ hball hr hT S u hu H]
  exact ZeroExtension.operator_apply_off D δ T ξ _ x hx

/-- A uniform, explicit radius, using the proved actual source-operator bound. -/
def radius : ℝ := 1/(1+16*inverseConstant*Real.exp 1)

theorem radius_pos : 0<radius := by
  have H := inverseConstant_nonneg
  unfold radius
  positivity

theorem radius_le_one : radius≤1 := by
  have H := inverseConstant_nonneg
  unfold radius
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [Real.exp_pos (1:ℝ)]

theorem radius_contraction : inverseConstant*8*Real.exp 1*radius≤1/2 := by
  have H := inverseConstant_nonneg
  have E := Real.exp_pos (1:ℝ)
  unfold radius
  have hd : 0<1+16*inverseConstant*Real.exp 1 := by positivity
  rw [←mul_div_assoc, mul_one]
  apply (div_le_iff₀ hd).2
  nlinarith

/-- No PDE inverse or nonlinear contraction is an extra mathematical hypothesis:
only the actual source's explicit smallness is required. -/
theorem exists_correction (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S : Space D) (hsmall : inverseConstant*‖S‖≤radius/2) :
    ∃ u : Space D, ∃ hu : ‖u‖≤radius,
      u=operator D hδ ξ hball hr hT (source D hδ ξ S u (hu.trans radius_le_one)) ∧
      ‖u‖≤2*inverseConstant*‖S‖ ∧
      ∀ v : Space D, ∀ hv : ‖v‖≤radius,
        v=operator D hδ ξ hball hr hT (source D hδ ξ S v (hv.trans radius_le_one)) → v=u := by
  let L := operator D hδ ξ hball hr hT
  let c := -NonlinearCoefficient.coefficient D hδ ξ
  have hL : ‖L‖≤ inverseConstant := operator_norm D hδ ξ hball hr hT
  have hc : ‖c‖≤8 := by
    dsimp only [c]
    rw [norm_neg]
    exact NonlinearCoefficient.coefficient_norm D hδ ξ
  have hcontract : ‖L‖*‖c‖*Real.exp 1*radius≤1/2 := by
    apply le_trans _ radius_contraction
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul hL hc (norm_nonneg c) inverseConstant_nonneg)
        (Real.exp_pos 1).le) radius_pos.le
  have hrsmall : ‖L S‖≤radius/2 :=
    (L.le_of_opNorm_le hL S).trans hsmall
  obtain ⟨u,hu,H,hunique⟩ := exists_unique_correction radius_pos.le radius_le_one
    L c (L S) hcontract hrsmall
  have H' : u=operator D hδ ξ hball hr hT (source D hδ ξ S u (hu.trans radius_le_one)) := by
    simpa only [source,map_add,NonlinearCoefficient.nonlinear,L,c] using H
  refine ⟨u,hu,H',?_,?_⟩
  · have hn := correction_norm radius_le_one L c (L S) u hu hcontract H
    exact hn.trans (by nlinarith [L.le_of_opNorm_le hL S])
  · intro v hv Hv
    apply hunique v hv
    simpa only [source,map_add,NonlinearCoefficient.nonlinear,L,c] using Hv

/-- Nonzero linear response forces the nonlinear fixed point itself to be nonzero. -/
theorem correction_ne_zero (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1)
    (H : u=operator D hδ ξ hball hr hT (source D hδ ξ S u hu))
    (hresponse : operator D hδ ξ hball hr hT S≠0) : u≠0 := by
  intro hu0
  subst u
  have E : (0 : Space D)=operator D hδ ξ hball hr hT S := by simpa using H
  exact hresponse E.symm

end PDELibNextR18.NonlinearCorrection
