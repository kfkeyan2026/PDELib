import PDELibNextR37.Bubble.ActualComplementCorrection
import PDELibNextR37.Bubble.InteriorGeometry
import PDELibNextR38.Bubble.DetunedEstimates

/-!
# Uniform nonlinear uniqueness in an enlarged original complement ball

Original private PDELib R46 proofs by OpenAI Codex (contributor larger_unique_r46).
An arbitrarily prescribed O(delta) bound fits strictly inside a larger
contraction ball. The actual uniform source estimates and original physical
linear solver derive nonlinear uniqueness on that ball, uniformly in every
admitted centre, positive small scale and detuning. No solution, inverse,
contraction bound or uniqueness hypothesis is supplied to the geometric theorem.
All original source, author and license notices remain in force.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR46.LargerBall
open PDELibNextR7.MovingProjection
open PDELibNextR8.WeightedSource
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR26.JacobiOperator (IsJacobiSolution)
open PDELibNextR28.BubblePotentialParameters (potential)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR36.SourceNorm
open PDELibNextR37.ComplementContraction
open PDELibNextR37.ActualComplementCorrection
open PDELibNextR38.DetunedEstimates

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- Enlarging the residual allowance creates an explicit positive radius margin. -/
theorem radiusFactor_enlarged {C q K : ℝ} (hC : 0<C) :
    radiusFactor C (q+K/(2*C))=K+radiusFactor C q := by
  have hcancel : 2*C*(K/(2*C))=K := by field_simp
  dsimp [radiusFactor]
  nlinarith

/-- The enlarged radius exceeds the requested old-family O(delta) coefficient. -/
theorem lt_radiusFactor_enlarged {C q K : ℝ} (hC : 0<C) (hq : 0≤q) :
    K<radiusFactor C (q+K/(2*C)) := by
  rw [radiusFactor_enlarged hC]
  exact lt_add_of_pos_right K (radiusFactor_pos hC hq)

/-- The sharper accepted fixed-point estimate places the actual correction
strictly inside its original contraction ball. -/
theorem strict_margin {C q δ s w a : ℝ} (hC : 0<C) (hδ : 0<δ)
    (ha : 0≤a) (hs : s≤q*δ) (hbound : w+a≤2*C*s) :
    w<radiusFactor C q*δ := by
  have H := mul_le_mul_of_nonneg_left hs (by positivity : 0≤2*C)
  have hpos : 0<2*C*δ := by positivity
  dsimp [radiusFactor]
  nlinarith

/-- Any requested O(delta) radius is strictly contained in a geometrically
proved uniform nonlinear uniqueness ball. Both fields and all three source
coefficients are identified, with no multiplier-size assumption. -/
theorem exists_uniform_pair_unique (D : Domain) {ρ M K : ℝ}
    (hρ : 0<ρ) (hM : 0≤M) (hK : 0<K) :
    ∃ R δ₀ : ℝ, K<R ∧ 0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ), δ<δ₀ → ball ξ ρ⊆D.region →
      ∀ (hsep : Separated D ρ ξ)
        (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
        (σ : ℝ), |σ|≤M*δ →
      ∀ (u v : Complement D hδ ξ hball) (a b : Fin 3 → ℝ),
        ‖u‖≤R*δ → ‖v‖≤R*δ →
        IsJacobiSolution D (potential D (δ,ξ))
          (PDELibNextR38.DetunedData.source D hδ hρ hsep σ (field D hδ ξ hball u)+
            sourceOperator D hδ ξ a) (field D hδ ξ hball u) →
        IsJacobiSolution D (potential D (δ,ξ))
          (PDELibNextR38.DetunedData.source D hδ hρ hsep σ (field D hδ ξ hball v)+
            sourceOperator D hδ ξ b) (field D hδ ξ hball v) →
        (u,a)=(v,b) := by
  obtain ⟨B,_hB,hgeometry⟩ := PDELibNextR37.InteriorGeometry.uniform_projection_geometry D hρ
  obtain ⟨C,δL,hC,hδL,hlinear⟩ :=
    PDELibNextR36.UniformComplementSolver.exists_uniform_solver_on_complement D hρ
  let q₀ := residualConstant ρ B (ρ/2)
  have hr : 0<ρ/2 := by positivity
  have hq₀ : 0≤q₀ := residualConstant_nonneg ρ B (ρ/2) hρ hr
  let q := detunedConstant q₀ M
  have hq : 0≤q := detunedConstant_nonneg hq₀ hM
  let Q := q+K/(2*C)
  have hqQ : q≤Q := le_add_of_nonneg_right (by positivity)
  have hQ : 0≤Q := hq.trans hqQ
  let R := radiusFactor C Q
  have hKR : K<R := lt_radiusFactor_enlarged hC hq
  let δ₀ := min δL (min 1 (min (smallScale C Q) (1/(M+1))))
  have hδ₀ : 0<δ₀ := lt_min hδL
    (lt_min (by norm_num) (lt_min (smallScale_pos hC hQ) (by positivity)))
  refine ⟨R,δ₀,hKR,hδ₀,?_⟩
  intro δ hδ ξ hsmall hinside hsep hball σ hσ u v a b hu hv hpu hpv
  have hdL : δ<δL := hsmall.trans_le (min_le_left _ _)
  have hrest := hsmall.trans_le (min_le_right _ _)
  have hd1 : δ<1 := hrest.trans_le (min_le_left _ _)
  have hδ1 : δ^2≤1 := by nlinarith
  have hrestM := hrest.trans_le (min_le_right _ _)
  have hdS : δ<smallScale C Q := hrestM.trans_le (min_le_left _ _)
  have hdM : δ<1/(M+1) := hrestM.trans_le (min_le_right _ _)
  have hMδ : M*δ≤1 := by
    have H := (lt_div_iff₀ (by positivity : 0<M+1)).mp hdM
    nlinarith
  obtain ⟨_hsep,hballR,houter⟩ := hgeometry ξ hinside
  obtain ⟨S,hS⟩ := hlinear δ hδ ξ hdL hinside hball
  have hbound (f : C(closure D.region,ℝ)) :
      ‖(S f).1‖+‖(S f).2‖≤C*sourceNorm D hδ ξ f := (hS f).2.1
  have hE : sourceNorm D hδ ξ
      (PDELibNextR38.DetunedData.defectMap D hδ hρ hsep σ)≤Q*δ :=
    (defect_sourceNorm_small D hδ hδ1 hρ hr hsep houter hballR hM hd1.le hMδ hσ).trans
      (mul_le_mul_of_nonneg_right hqQ hδ.le)
  have hA : sourceNorm D hδ ξ
      (PDELibNextR38.DetunedData.coefficientMap D hδ hρ hsep σ)≤8+Q*δ :=
    (coefficient_sourceNorm_small D hδ hδ1 hρ hr hsep houter hballR hM hd1.le hMδ hσ).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hqQ hδ.le))
  obtain ⟨w,c,_hw,_hfixed,_hjoint,hunique⟩ := exists_correction_of_solver D hδ ξ hball
    hC hQ hdS S hbound (PDELibNextR38.DetunedData.defectMap D hδ hρ hsep σ)
    (PDELibNextR38.DetunedData.coefficientMap D hδ hρ hsep σ) hE hA
  have huF : (u,a)=S (PDELibNextR38.DetunedData.source D hδ hρ hsep σ
      (field D hδ ξ hball u)) := (hS _).2.2 u a hpu
  have hvF : (v,b)=S (PDELibNextR38.DetunedData.source D hδ hρ hsep σ
      (field D hδ ξ hball v)) := (hS _).2.2 v b hpv
  exact (hunique u a hu huF).trans (hunique v b hv hvF).symm

end PDELibNextR46.LargerBall
