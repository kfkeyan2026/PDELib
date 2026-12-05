import PDELibNextR37.Bubble.ActualComplementCorrection
import PDELibNextR37.Bubble.ClosedNonlinearSource
import PDELibNextR37.Bubble.InteriorGeometry

/-!
# Full-domain small-scale nonlinear correction for the actual projected bubble

Original private PDELib R37 proofs by OpenAI Codex (contributor fixedpoint_r37).
For every fixed Perron-regular planar domain and positive interior margin, the
actual R36 all-domain inverse and the proved geometric coefficient estimates
produce a unique small nonlinear complement correction, including its actual
three augmentation coefficients. No inverse, residual estimate, contraction,
nonlinear solution or multiplier vanishing is a premise of the final theorem.
All inherited authors/licenses are retained. Personal research use only.
-/
noncomputable section
open Set Metric
namespace PDELibNextR37.UniformNonlinearCorrection
open PDELibNextR7.MovingProjection
open PDELibNextR8.WeightedSource
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR26.JacobiOperator (IsJacobiSolution)
open PDELibNextR28.BubblePotentialParameters (potential)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR36.SourceNorm
open ClosedProjectedData ClosedProjectedEstimates
open ComplementContraction ActualComplementCorrection

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- Uniform nonlinear correction on the whole original domain. The three
physical multipliers are retained and bounded; no reduced zero is asserted. -/
theorem exists_uniform_correction (D : Domain) {ρ : ℝ} (hρ : 0<ρ) :
    ∃ K δ₀ : ℝ,0<K ∧ 0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ),δ<δ₀ → ball ξ ρ⊆D.region →
      ∃ (hsep : Separated D ρ ξ)
        (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
        (w : Complement D hδ ξ hball) (c : Fin 3 → ℝ),
        ‖w‖≤K*δ ∧
        IsJacobiSolution D (potential D (δ,ξ))
          (ClosedNonlinearSource.source D hδ hρ hsep (field D hδ ξ hball w)+
            sourceOperator D hδ ξ c) (field D hδ ξ hball w) ∧
        ‖w‖+‖c‖≤K*δ ∧
        ∀ (v : Complement D hδ ξ hball) (a : Fin 3 → ℝ),‖v‖≤K*δ →
          IsJacobiSolution D (potential D (δ,ξ))
            (ClosedNonlinearSource.source D hδ hρ hsep (field D hδ ξ hball v)+
              sourceOperator D hδ ξ a) (field D hδ ξ hball v) → (v,a)=(w,c) := by
  obtain ⟨R,_hR,hgeometry⟩ := InteriorGeometry.uniform_projection_geometry D hρ
  obtain ⟨C,δL,hC,hδL,hlinear⟩ := PDELibNextR36.UniformComplementSolver.exists_uniform_solver D hρ
  let q := residualConstant ρ R (ρ/2)
  have hr : 0<ρ/2 := by positivity
  have hq : 0≤q := residualConstant_nonneg ρ R (ρ/2) hρ hr
  let K := radiusFactor C q
  have hK : 0<K := radiusFactor_pos hC hq
  let δ₀ := min δL (min 1 (smallScale C q))
  have hδ₀ : 0<δ₀ := lt_min hδL (lt_min (by norm_num) (smallScale_pos hC hq))
  refine ⟨K,δ₀,hK,hδ₀,?_⟩
  intro δ hδ ξ hsmall hinside
  have hdL : δ<δL := hsmall.trans_le (min_le_left _ _)
  have hrest := hsmall.trans_le (min_le_right _ _)
  have hd1 : δ<1 := hrest.trans_le (min_le_left _ _)
  have hδ1 : δ^2≤1 := by nlinarith
  have hdS : δ<smallScale C q := hrest.trans_le (min_le_right _ _)
  obtain ⟨hsep,hballR,houter⟩ := hgeometry ξ hinside
  obtain ⟨hball,S,hS⟩ := hlinear δ hδ ξ hdL hinside
  have hbound (f : C(closure D.region,ℝ)) : ‖(S f).1‖+‖(S f).2‖≤C*sourceNorm D hδ ξ f :=
    (hS f).2.1
  have hE := defect_sourceNorm D hδ hδ1 hρ hr hsep houter hballR
  have hA := coefficient_sourceNorm D hδ hδ1 hρ hr hsep houter hballR
  obtain ⟨w,c,hw,hfixed,hjoint,hunique⟩ := exists_correction_of_solver D hδ ξ hball
    hC hq hdS S hbound (defectMap D hδ hρ hsep) (coefficientMap D hδ hρ hsep) hE hA
  refine ⟨hsep,hball,w,c,hw,?_,?_,?_⟩
  · have H := (hS (ClosedNonlinearSource.source D hδ hρ hsep (field D hδ ξ hball w))).1
    change (w,c)=S (ClosedNonlinearSource.source D hδ hρ hsep (field D hδ ξ hball w)) at hfixed
    rw [←hfixed] at H
    exact H
  · calc
      ‖w‖+‖c‖ ≤ 2*C*sourceNorm D hδ ξ (defectMap D hδ hρ hsep) := hjoint
      _ ≤ 2*C*(q*δ) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ K*δ := by dsimp [K,radiusFactor]; nlinarith
  · intro v a hv Hv
    apply hunique v a hv
    exact (hS (ClosedNonlinearSource.source D hδ hρ hsep (field D hδ ξ hball v))).2.2 v a Hv

end PDELibNextR37.UniformNonlinearCorrection
