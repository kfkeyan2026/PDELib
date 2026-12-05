import PDELibNextR37.Bubble.ActualComplementCorrection
import PDELibNextR38.Bubble.DetunedEstimates
import PDELibNextR38.Bubble.DetunedStability
import PDELibNextR37.Bubble.InteriorGeometry

/-!
# A uniform Lipschitz family of actual load-detuned corrections

Original private PDELib R38 proof by OpenAI Codex (contributor correction_r38).
The actual load is matchingLoad * exp σ, with |σ|≤Mδ. All weighted
coefficient bounds are derived from the actual Perron projected bubble and the
proved exponential detuning estimates. The accepted R36 full-domain inverse
constructs the actual original three-moment correction and its three physical
multipliers, uniformly in all admitted centres, scales and detunings.
The same physical inverse is used for every detuning, so the joint Lipschitz
estimate for the correction and all three multipliers is a conclusion.
No inverse, residual estimate, nonlinear solution, or multiplier vanishing is
assumed in the final theorem. Inherited authors and licenses are retained.
Personal research use only.
-/
noncomputable section
open Set Metric
namespace PDELibNextR38.DetunedCorrectionFamily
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

/-- The actual corrections form a jointly Lipschitz family in the logarithmic
load on the full original three-moment complement. Both the Lipschitz constant
and the O(δ) constant are uniform in the admissible moving centre and scale.
No parameter derivative or vanishing of the three multipliers is asserted. -/
theorem exists_uniform_family (D : Domain) {ρ M : ℝ} (hρ : 0<ρ) (hM : 0≤M) :
    ∃ K L δ₀ : ℝ,0<K ∧ 0<L ∧ 0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ),
        δ<δ₀ → ball ξ ρ⊆D.region →
      ∃ (hsep : Separated D ρ ξ)
        (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
        (w : {σ : ℝ // |σ|≤M*δ} → Complement D hδ ξ hball)
        (c : {σ : ℝ // |σ|≤M*δ} → Fin 3 → ℝ),
        (∀ σ, ‖w σ‖≤K*δ ∧
          IsJacobiSolution D (potential D (δ,ξ))
            (DetunedData.source D hδ hρ hsep σ.val (field D hδ ξ hball (w σ))+
              sourceOperator D hδ ξ (c σ)) (field D hδ ξ hball (w σ)) ∧
          ‖w σ‖+‖c σ‖≤K*δ ∧
          ∀ (v : Complement D hδ ξ hball) (a : Fin 3 → ℝ),‖v‖≤K*δ →
            IsJacobiSolution D (potential D (δ,ξ))
              (DetunedData.source D hδ hρ hsep σ.val (field D hδ ξ hball v)+
                sourceOperator D hδ ξ a) (field D hδ ξ hball v) → (v,a)=(w σ,c σ)) ∧
        ∀ σ τ, ‖w σ-w τ‖+‖c σ-c τ‖≤L*|σ.val-τ.val| := by
  classical
  obtain ⟨R,_hR,hgeometry⟩ := PDELibNextR37.InteriorGeometry.uniform_projection_geometry D hρ
  obtain ⟨C,δL,hC,hδL,hlinear⟩ := PDELibNextR36.UniformComplementSolver.exists_uniform_solver D hρ
  let q₀ := residualConstant ρ R (ρ/2)
  have hr : 0<ρ/2 := by positivity
  have hq₀ : 0≤q₀ := residualConstant_nonneg ρ R (ρ/2) hρ hr
  let q := detunedConstant q₀ M
  have hq : 0≤q := detunedConstant_nonneg hq₀ hM
  let K := radiusFactor C q
  let L := 2*C*(8+q₀)*(Real.exp 1)^2
  have hK : 0<K := radiusFactor_pos hC hq
  have hL : 0<L := by dsimp [L]; positivity
  let δ₀ := min δL (min 1 (min (smallScale C q) (1/(M+1))))
  have hδ₀ : 0<δ₀ := lt_min hδL
    (lt_min (by norm_num) (lt_min (smallScale_pos hC hq) (by positivity)))
  refine ⟨K,L,δ₀,hK,hL,hδ₀,?_⟩
  intro δ hδ ξ hsmall hinside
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
  have hE (σ : {σ : ℝ // |σ|≤M*δ}) :=
    defect_sourceNorm_small D hδ hδ1 hρ hr hsep houter hballR hM hd1.le hMδ σ.property
  have hA (σ : {σ : ℝ // |σ|≤M*δ}) :=
    coefficient_sourceNorm_small D hδ hδ1 hρ hr hsep houter hballR hM hd1.le hMδ σ.property
  have hsol (σ : {σ : ℝ // |σ|≤M*δ}) := exists_correction_of_solver D hδ ξ hball
    hC hq hdS S hbound (defectMap D hδ hρ hsep σ.val)
    (coefficientMap D hδ hρ hsep σ.val) (hE σ) (hA σ)
  choose w c hw hfixed hjoint hunique using hsol
  refine ⟨hsep,hball,w,c,?_,?_⟩
  · intro σ
    refine ⟨hw σ,?_,?_,?_⟩
    · have H := (hS (DetunedData.source D hδ hρ hsep σ.val (field D hδ ξ hball (w σ)))).1
      have hfix := hfixed σ
      change (w σ,c σ)=S (DetunedData.source D hδ hρ hsep σ.val (field D hδ ξ hball (w σ))) at hfix
      rw [←hfix] at H
      exact H
    · calc
        ‖w σ‖+‖c σ‖ ≤ 2*C*sourceNorm D hδ ξ (defectMap D hδ hρ hsep σ.val) := hjoint σ
        _ ≤ 2*C*(q*δ) := mul_le_mul_of_nonneg_left (hE σ) (by positivity)
        _ ≤ K*δ := by dsimp [K,radiusFactor]; nlinarith
    · intro v a hv Hv
      apply hunique σ v a hv
      exact (hS (DetunedData.source D hδ hρ hsep σ.val (field D hδ ξ hball v))).2.2 v a Hv
  · intro σ τ
    have hbase : sourceNorm D hδ ξ
        (PDELibNextR37.ClosedProjectedData.coefficientMap D hδ hρ hsep)≤8+q₀ := by
      have H := PDELibNextR37.ClosedProjectedEstimates.coefficient_sourceNorm
        D hδ hδ1 hρ hr hsep houter hballR
      have Hq : q₀*δ≤q₀ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hd1.le hq₀
      exact H.trans (by change 8+q₀*δ≤8+q₀; linarith)
    exact DetunedStability.joint_difference_of_solver D hδ hρ hsep hball hC hq hdS
      S hbound (hE σ) (hA σ) hbase (σ.property.trans hMδ) (τ.property.trans hMδ)
      (w σ) (w τ) (c σ) (c τ) (hw σ) (hw τ) (hfixed σ) (hfixed τ)

end PDELibNextR38.DetunedCorrectionFamily
