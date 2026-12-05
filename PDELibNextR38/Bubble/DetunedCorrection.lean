import PDELibNextR37.Bubble.ActualComplementCorrection
import PDELibNextR38.Bubble.DetunedEstimates
import PDELibNextR37.Bubble.InteriorGeometry

/-!
# Uniform full-domain nonlinear correction with an actual load parameter

Original private PDELib R38 proof by OpenAI Codex (contributor correction_r38).
The actual load is matchingLoad * exp σ, with |σ|≤Mδ. All weighted
coefficient bounds are derived from the actual Perron projected bubble and the
proved exponential detuning estimates. The accepted R36 full-domain inverse
constructs the actual original three-moment correction and its three physical
multipliers, uniformly in all admitted centres, scales and detunings.
No inverse, residual estimate, nonlinear solution, or multiplier vanishing is
assumed in the final theorem. Inherited authors and licenses are retained.
Personal research use only.
-/
noncomputable section
open Set Metric
namespace PDELibNextR38.DetunedCorrection
open PDELibNextR7.MovingProjection
open PDELibNextR8.WeightedSource
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR26.JacobiOperator (IsJacobiSolution)
open PDELibNextR28.BubblePotentialParameters (potential)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR36.SourceNorm
open PDELibNextR37.ClosedProjectedEstimates
open PDELibNextR37.ComplementContraction PDELibNextR37.ActualComplementCorrection
open PDELibNextR38.DetunedData PDELibNextR38.DetunedEstimates

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- A uniform nonlinear correction for the genuine load-detuned equation on
the entire original domain. The source coefficients remain physical Q
multipliers; their vanishing and any reduced zero are not asserted. -/
theorem exists_uniform_correction (D : Domain) {ρ M : ℝ} (hρ : 0<ρ) (hM : 0≤M) :
    ∃ K δ₀ : ℝ,0<K ∧ 0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ) (σ : ℝ),
        δ<δ₀ → ball ξ ρ⊆D.region → |σ|≤M*δ →
      ∃ (hsep : Separated D ρ ξ)
        (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
        (w : Complement D hδ ξ hball) (c : Fin 3 → ℝ),
        ‖w‖≤K*δ ∧
        IsJacobiSolution D (potential D (δ,ξ))
          (DetunedData.source D hδ hρ hsep σ (field D hδ ξ hball w)+
            sourceOperator D hδ ξ c) (field D hδ ξ hball w) ∧
        ‖w‖+‖c‖≤K*δ ∧
        ∀ (v : Complement D hδ ξ hball) (a : Fin 3 → ℝ),‖v‖≤K*δ →
          IsJacobiSolution D (potential D (δ,ξ))
            (DetunedData.source D hδ hρ hsep σ (field D hδ ξ hball v)+
              sourceOperator D hδ ξ a) (field D hδ ξ hball v) → (v,a)=(w,c) := by
  obtain ⟨R,_hR,hgeometry⟩ := PDELibNextR37.InteriorGeometry.uniform_projection_geometry D hρ
  obtain ⟨C,δL,hC,hδL,hlinear⟩ := PDELibNextR36.UniformComplementSolver.exists_uniform_solver D hρ
  let q := detunedConstant (residualConstant ρ R (ρ/2)) M
  have hr : 0<ρ/2 := by positivity
  have hq : 0≤q := detunedConstant_nonneg (residualConstant_nonneg ρ R (ρ/2) hρ hr) hM
  let K := radiusFactor C q
  have hK : 0<K := radiusFactor_pos hC hq
  let δ₀ := min δL (min 1 (min (smallScale C q) (1/(M+1))))
  have hδ₀ : 0<δ₀ := lt_min hδL
    (lt_min (by norm_num) (lt_min (smallScale_pos hC hq) (by positivity)))
  refine ⟨K,δ₀,hK,hδ₀,?_⟩
  intro δ hδ ξ σ hsmall hinside hσ
  have hdL : δ<δL := hsmall.trans_le (min_le_left _ _)
  have hrest := hsmall.trans_le (min_le_right _ _)
  have hd1 : δ<1 := hrest.trans_le (min_le_left _ _)
  have hδ1 : δ^2≤1 := by nlinarith
  have hrestM := hrest.trans_le (min_le_right _ _)
  have hdS : δ<smallScale C q := hrestM.trans_le (min_le_left _ _)
  have hdM : δ<1/(M+1) := hrestM.trans_le (min_le_right _ _)
  have hMδ : M*δ≤1 := by
    have H := (lt_div_iff₀ (by positivity : 0<M+1)).mp hdM
    nlinarith
  obtain ⟨hsep,hballR,houter⟩ := hgeometry ξ hinside
  obtain ⟨hball,S,hS⟩ := hlinear δ hδ ξ hdL hinside
  have hbound (f : C(closure D.region,ℝ)) : ‖(S f).1‖+‖(S f).2‖≤C*sourceNorm D hδ ξ f :=
    (hS f).2.1
  have hE := defect_sourceNorm_small D hδ hδ1 hρ hr hsep houter hballR hM hd1.le hMδ hσ
  have hA := coefficient_sourceNorm_small D hδ hδ1 hρ hr hsep houter hballR hM hd1.le hMδ hσ
  obtain ⟨w,c,hw,hfixed,hjoint,hunique⟩ := exists_correction_of_solver D hδ ξ hball
    hC hq hdS S hbound (defectMap D hδ hρ hsep σ) (coefficientMap D hδ hρ hsep σ) hE hA
  refine ⟨hsep,hball,w,c,hw,?_,?_,?_⟩
  · have H := (hS (DetunedData.source D hδ hρ hsep σ (field D hδ ξ hball w))).1
    change (w,c)=S (DetunedData.source D hδ hρ hsep σ (field D hδ ξ hball w)) at hfixed
    rw [←hfixed] at H
    exact H
  · calc
      ‖w‖+‖c‖ ≤ 2*C*sourceNorm D hδ ξ (defectMap D hδ hρ hsep σ) := hjoint
      _ ≤ 2*C*(q*δ) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ K*δ := by dsimp [K,radiusFactor]; nlinarith
  · intro v a hv Hv
    apply hunique v a hv
    exact (hS (DetunedData.source D hδ hρ hsep σ (field D hδ ξ hball v))).2.2 v a Hv

end PDELibNextR38.DetunedCorrection
