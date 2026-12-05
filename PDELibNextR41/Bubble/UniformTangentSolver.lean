import PDELibNextR41.Bubble.TangentSolver
import PDELibNextR39.Bubble.DetunedDerivativeBounds
import PDELibNextR38.Bubble.DetunedEstimates
import PDELibNextR37.Bubble.InteriorGeometry

/-!
# Uniform augmented right inverse at the actual nonlinear potential

Original private PDELib R41 proofs by OpenAI Codex (contributor physical_load_calculus).
The genuine R36 full-domain solver and the actual R38 projected-coefficient
estimates give a uniformly bounded inverse at λσ exp(P+u), for every correction
in a fixed O(δ) ball of the original zero-trace three-moment complement.
The final theorem assumes domain geometry and the stated correction-ball bound;
it does not assume an inverse or a weighted perturbation estimate. Applying it
to the actual nonlinear family discharges the correction bound separately.
The multipliers remain present: this is an augmented complement inverse, not
an inverse of the whole unaugmented operator. No centre/scale differentiability,
Robin asymptotics or reduced zero is claimed. All inherited authors and license
notices are retained. Personal research only; no external publication.
-/

noncomputable section
open Set Metric

namespace PDELibNextR41.UniformTangentSolver

open PDELibNextR7.MovingProjection
open PDELibNextR8.WeightedSource
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR26.JacobiOperator (IsJacobiSolution)
open PDELibNextR28.BubblePotentialParameters (potential)
open PDELibNextR29.SmoothAugmentedJacobi (Complement)
open PDELibNextR29.SmoothBubbleSource (sourceOperator)
open PDELibNextR36.SourceNorm
open PDELibNextR37.ActualComplementCorrection (field)
open PDELibNextR37.ComplementContraction
open PDELibNextR38.DetunedEstimates
open PDELibNextR39.DetunedSourceCalculus

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- Every O(δ) correction gives an actual uniformly invertible augmented
linearization, for all physical sources and all admissible centres, scales and
closed-window logarithmic loads. The constants come from domain geometry. -/
theorem exists_uniform_solver (D : Domain) {ρ K M : ℝ}
    (hρ : 0<ρ) (hK : 0<K) (hM : 0≤M) :
    ∃ C δ₀ : ℝ, 0<C ∧ 0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ), δ<δ₀ → ball ξ ρ⊆D.region →
      ∀ (hsep : Separated D ρ ξ)
        (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
        (σ : ℝ), |σ|≤M*δ →
      ∀ (u : Complement D hδ ξ hball), ‖u‖≤K*δ →
      ∃ T : C(closure D.region,ℝ) →L[ℝ] Complement D hδ ξ hball × (Fin 3 → ℝ),
      ∀ f : C(closure D.region,ℝ),
        IsJacobiSolution D (parameterField D hδ hρ hsep σ (field D hδ ξ hball u))
          (f+sourceOperator D hδ ξ (T f).2) (field D hδ ξ hball (T f).1) ∧
        ‖(T f).1‖+‖(T f).2‖≤C*sourceNorm D hδ ξ f ∧
        ∀ (v : Complement D hδ ξ hball) (a : Fin 3 → ℝ),
          IsJacobiSolution D (parameterField D hδ hρ hsep σ (field D hδ ξ hball u))
            (f+sourceOperator D hδ ξ a) (field D hδ ξ hball v) → (v,a)=T f := by
  obtain ⟨R,_hR,hgeometry⟩ := PDELibNextR37.InteriorGeometry.uniform_projection_geometry D hρ
  obtain ⟨C,δL,hC,hδL,hlinear⟩ :=
    PDELibNextR36.UniformComplementSolver.exists_uniform_solver_on_complement D hρ
  let q₀ := residualConstant ρ R (ρ/2)
  have hr : 0<ρ/2 := by positivity
  have hq₀ : 0≤q₀ := residualConstant_nonneg ρ R (ρ/2) hρ hr
  let q := detunedConstant q₀ M
  have hq : 0≤q := detunedConstant_nonneg hq₀ hM
  let Q := q+K/(2*C)
  have hqQ : q≤Q := le_add_of_nonneg_right (by positivity)
  have hQ : 0≤Q := hq.trans hqQ
  have hKQ : K≤radiusFactor C Q := by
    have hcancel : 2*C*(K/(2*C))=K := by field_simp
    dsimp [radiusFactor,Q]
    nlinarith
  let δ₀ := min δL (min 1 (min (1/(M+1)) (smallScale C Q)))
  have hδ₀ : 0<δ₀ := lt_min hδL
    (lt_min (by norm_num) (lt_min (by positivity) (smallScale_pos hC hQ)))
  refine ⟨2*C,δ₀,by positivity,hδ₀,?_⟩
  intro δ hδ ξ hsmall hinside hsep hball σ hσ u hu
  have hdL : δ<δL := hsmall.trans_le (min_le_left _ _)
  have hrest := hsmall.trans_le (min_le_right _ _)
  have hd1 : δ<1 := hrest.trans_le (min_le_left _ _)
  have hδ1 : δ^2≤1 := by nlinarith
  have hrest := hrest.trans_le (min_le_right _ _)
  have hdM : δ<1/(M+1) := hrest.trans_le (min_le_left _ _)
  have hdS : δ<smallScale C Q := hrest.trans_le (min_le_right _ _)
  have hMδ : M*δ≤1 := by
    have H := (lt_div_iff₀ (by positivity : 0<M+1)).mp hdM
    nlinarith
  obtain ⟨_hsep,hballR,houter⟩ := hgeometry ξ hinside
  obtain ⟨S,hS⟩ := hlinear δ hδ ξ hdL hinside hball
  have hE : sourceNorm D hδ ξ (PDELibNextR38.DetunedData.defectMap D hδ hρ hsep σ)≤Q*δ :=
    (defect_sourceNorm_small D hδ hδ1 hρ hr hsep houter hballR hM hd1.le hMδ hσ).trans
      (mul_le_mul_of_nonneg_right hqQ hδ.le)
  have hA : sourceNorm D hδ ξ (PDELibNextR38.DetunedData.coefficientMap D hδ hρ hsep σ)≤8+Q*δ :=
    (coefficient_sourceNorm_small D hδ hδ1 hρ hr hsep houter hballR hM hd1.le hMδ hσ).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hqQ hδ.le))
  have hu' : ‖field D hδ ξ hball u‖≤radiusFactor C Q*δ :=
    hu.trans (mul_le_mul_of_nonneg_right hKQ hδ.le)
  obtain ⟨hθ,hθ1,_hz,hhalf⟩ := smallScale_bounds hC hQ hδ hdS
  have hp : C*sourceNorm D hδ ξ
      (parameterField D hδ hρ hsep σ (field D hδ ξ hball u)-potential D (δ,ξ))≤1/2 := by
    change C*sourceNorm D hδ ξ (stateField D hδ hρ hsep σ (field D hδ ξ hball u))≤1/2
    exact (mul_le_mul_of_nonneg_left
      (PDELibNextR39.DetunedDerivativeBounds.stateField_sourceNorm_bound
        D hδ hρ hsep σ (field D hδ ξ hball u) hE hA hθ.le hθ1 hu') hC.le).trans hhalf
  exact TangentSolver.exists_solver D hδ ξ hball C hC
    (potential D (δ,ξ)) (parameterField D hδ hρ hsep σ (field D hδ ξ hball u)) S hS hp

end PDELibNextR41.UniformTangentSolver
