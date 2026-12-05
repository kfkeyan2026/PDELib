import PDELibNextR39.Bubble.DetunedDerivative

/-!
# Load derivatives of the actual uniform full-domain complement family

Original private PDELib R39 proof by OpenAI Codex (contributor derivative_r39).
The accepted R38 family and actual R36 solver determine an ambient load family.
Its derivative and differentiated original Jacobi PDE are proved at every
interior load value. The state and multiplier functions are the actual physical
ones, not prescribed differentiable surrogate maps. Inherited authors/licenses
retained. Personal research use only.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace PDELibNextR39.DetunedDerivativeFamily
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
open DetunedDerivativeTools

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedAddCommGroup (Complement D hδ ξ hball) := inferInstance
local instance (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region) :
    NormedSpace ℝ (Complement D hδ ξ hball) := inferInstance

/-- A genuinely differentiable load family of original complement solutions.
All estimates and inverse properties are proved from the domain geometry.
Differentiation is only in the interior load interval at fixed scale and centre. -/
theorem exists_uniform_derivative_family (D : Domain) {ρ M : ℝ}
    (hρ : 0<ρ) (hM : 0<M) :
    ∃ K L δ₀ : ℝ,0<K ∧ 0<L ∧ 0<δ₀ ∧
      ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ),δ<δ₀ → ball ξ ρ⊆D.region →
      ∃ (hsep : Separated D ρ ξ)
        (hball : closedBall ξ (2*(δ*Real.exp 1))⊆D.region)
        (w : ℝ → Complement D hδ ξ hball) (c : ℝ → Fin 3 → ℝ),
        (∀ σ : ℝ,|σ|≤M*δ →
          IsJacobiSolution D (potential D (δ,ξ))
            (PDELibNextR38.DetunedData.source D hδ hρ hsep σ (field D hδ ξ hball (w σ))+
              sourceOperator D hδ ξ (c σ)) (field D hδ ξ hball (w σ)) ∧
          ‖w σ‖+‖c σ‖≤K*δ) ∧
        (∀ σ τ : ℝ,|σ|≤M*δ → |τ|≤M*δ →
          ‖w σ-w τ‖+‖c σ-c τ‖≤L*|σ-τ|) ∧
        ∀ σ : ℝ,|σ|<M*δ →
          ∃ (v : Complement D hδ ξ hball) (a : Fin 3 → ℝ),
            HasDerivAt w v σ ∧ HasDerivAt c a σ ∧
            IsJacobiSolution D (potential D (δ,ξ))
              (DetunedSourceCalculus.parameterField D hδ hρ hsep σ (field D hδ ξ hball (w σ))+
               DetunedSourceCalculus.stateField D hδ hρ hsep σ (field D hδ ξ hball (w σ))*
                 field D hδ ξ hball v+sourceOperator D hδ ξ a)
              (field D hδ ξ hball v) := by
  obtain ⟨K,L,δF,hK,hL,hδF,hfamily⟩ :=
    PDELibNextR38.DetunedCorrectionFamily.exists_uniform_family D hρ hM.le
  obtain ⟨R,_hR,hgeometry⟩ := PDELibNextR37.InteriorGeometry.uniform_projection_geometry D hρ
  obtain ⟨C,δL,hC,hδL,hlinear⟩ :=
    PDELibNextR36.UniformComplementSolver.exists_uniform_solver_on_complement D hρ
  let q₀ := residualConstant ρ R (ρ/2)
  have hr : 0<ρ/2 := by positivity
  have hq₀ : 0≤q₀ := residualConstant_nonneg ρ R (ρ/2) hρ hr
  let q := detunedConstant q₀ M
  have hq : 0≤q := detunedConstant_nonneg hq₀ hM.le
  let Q := q+K/(2*C)
  have hqQ : q≤Q := le_add_of_nonneg_right (by positivity)
  have hQ : 0≤Q := hq.trans hqQ
  have hKQ : K≤radiusFactor C Q := by
    have hcancel : 2*C*(K/(2*C))=K := by field_simp
    dsimp [radiusFactor,Q]
    nlinarith
  let δ₀ := min δF (min δL (min 1 (min (1/(M+1)) (smallScale C Q))))
  have hδ₀ : 0<δ₀ := lt_min hδF (lt_min hδL
    (lt_min (by norm_num) (lt_min (by positivity) (smallScale_pos hC hQ))))
  refine ⟨K,L,δ₀,hK,hL,hδ₀,?_⟩
  intro δ hδ ξ hsmall hinside
  have hdF : δ<δF := hsmall.trans_le (min_le_left _ _)
  have hrest := hsmall.trans_le (min_le_right _ _)
  have hdL : δ<δL := hrest.trans_le (min_le_left _ _)
  have hrest := hrest.trans_le (min_le_right _ _)
  have hd1 : δ<1 := hrest.trans_le (min_le_left _ _)
  have hδ1 : δ^2≤1 := by nlinarith
  have hrest := hrest.trans_le (min_le_right _ _)
  have hdM : δ<1/(M+1) := hrest.trans_le (min_le_left _ _)
  have hdS : δ<smallScale C Q := hrest.trans_le (min_le_right _ _)
  have hMδ : M*δ≤1 := by
    have H := (lt_div_iff₀ (by positivity : 0<M+1)).mp hdM
    nlinarith
  obtain ⟨hsep,hball,u,b,hu,hlip⟩ := hfamily δ hδ ξ hdF hinside
  obtain ⟨_hsep,hballR,houter⟩ := hgeometry ξ hinside
  obtain ⟨S,hS⟩ := hlinear δ hδ ξ hdL hinside hball
  have hbound (f : C(closure D.region,ℝ)) :
      ‖(S f).1‖+‖(S f).2‖≤C*sourceNorm D hδ ξ f := (hS f).2.1
  have hfixed (t : {σ : ℝ // |σ|≤M*δ}) :
      (u t,b t)=S (PDELibNextR38.DetunedData.source D hδ hρ hsep t.val
        (field D hδ ξ hball (u t))) :=
    (hS _).2.2 (u t) (b t) (hu t).2.1
  let w : ℝ → Complement D hδ ξ hball := intervalExtension (M*δ) u
  let c : ℝ → Fin 3 → ℝ := DetunedDerivative.response D hδ hρ hsep hball S w
  have hw_on (t : ℝ) (ht : |t|≤M*δ) : w t=u ⟨t,ht⟩ := intervalExtension_on _ _ _ ht
  have hc_on (t : ℝ) (ht : |t|≤M*δ) : c t=b ⟨t,ht⟩ := by
    change (S (PDELibNextR38.DetunedData.source D hδ hρ hsep t
      (field D hδ ξ hball (w t)))).2=b ⟨t,ht⟩
    rw [hw_on t ht]
    exact congrArg Prod.snd (hfixed ⟨t,ht⟩).symm
  refine ⟨hsep,hball,w,c,?_,?_,?_⟩
  · intro σ hσ
    rw [hw_on σ hσ,hc_on σ hσ]
    exact ⟨(hu ⟨σ,hσ⟩).2.1,(hu ⟨σ,hσ⟩).2.2.1⟩
  · intro σ τ hσ hτ
    rw [hw_on σ hσ,hw_on τ hτ,hc_on σ hσ,hc_on τ hτ]
    exact hlip ⟨σ,hσ⟩ ⟨τ,hτ⟩
  · intro σ hσ
    have hE : sourceNorm D hδ ξ (PDELibNextR38.DetunedData.defectMap D hδ hρ hsep σ)≤Q*δ := by
      exact (defect_sourceNorm_small D hδ hδ1 hρ hr hsep houter hballR hM.le hd1.le hMδ hσ.le).trans
        (mul_le_mul_of_nonneg_right hqQ hδ.le)
    have hA : sourceNorm D hδ ξ (PDELibNextR38.DetunedData.coefficientMap D hδ hρ hsep σ)≤8+Q*δ := by
      exact (coefficient_sourceNorm_small D hδ hδ1 hρ hr hsep houter hballR hM.le hd1.le hMδ hσ.le).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hqQ hδ.le))
    have hw : ‖w σ‖≤radiusFactor C Q*δ := by
      rw [hw_on σ hσ.le]
      exact (hu ⟨σ,hσ.le⟩).1.trans (mul_le_mul_of_nonneg_right hKQ hδ.le)
    have hwc : ContinuousAt w σ := intervalExtension_continuousAt hL.le hσ u
      (fun s t=>(le_add_of_nonneg_right (norm_nonneg (b s-b t))).trans (hlip s t))
    have hlocal : ∀ᶠ t in 𝓝 σ,w t=
        (S (PDELibNextR38.DetunedData.source D hδ hρ hsep t (field D hδ ξ hball (w t)))).1 := by
      filter_upwards [admissible_nhds hσ] with t ht
      rw [hw_on t ht]
      exact congrArg Prod.fst (hfixed ⟨t,ht⟩)
    obtain ⟨v,a,hv,ha,Hp⟩ := DetunedDerivative.exists_derivative_of_solver D hδ hρ hsep hball
      hC hQ hdS S hbound hE hA w hw hwc hlocal
    refine ⟨v,a,hv,ha,?_⟩
    have HS := (hS (DetunedSourceCalculus.parameterField D hδ hρ hsep σ
      (field D hδ ξ hball (w σ))+DetunedSourceCalculus.stateField D hδ hρ hsep σ
      (field D hδ ξ hball (w σ))*field D hδ ξ hball v)).1
    rw [←Hp] at HS
    exact HS

end PDELibNextR39.DetunedDerivativeFamily
