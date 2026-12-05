import PDELibNextR24.Bubble.GelfandWeakEquation
import PDELibNextR24.Bubble.ProjectedResidualSmallness
import PDELibNextR24.Bubble.ProjectedNonlinearWeakExistence

/-!
# The actual projection residual gives a total Gelfand field on the inner disk

Original private PDELib R24 proof by OpenAI Codex /root. The source is the
computed residual of the actual Perron projection. A positive explicit scale
threshold implies both inverse and nonlinear source admissibility; neither is
assumed as a separate analytic estimate. The resulting total field satisfies
its actual Gelfand weak PDE with three retained augmentation multipliers.
Its inner-circle trace is the projection's trace there, not zero. General-domain
zero Dirichlet construction and multiplier cancellation remain unproved.
Inherited author credits, dependency notices and private research scope apply.
-/
noncomputable section
open Set Metric Real MeasureTheory
namespace PDELibNextR24.GelfandResidualClosure
open PDELibNextR7.MovingProjection
open PDELibNextR8 WeightedSource LocalFourierSource
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16 FullLinear
open PDELibNextR20.AugmentedSourceFourier
open PDELibNextR23
open ProjectedNonlinearCorrection ProjectedResidualSmallness

/-- Actual matched Gelfand coefficient, with its genuine positive sign. -/
theorem matchingLoad_pos (D : Domain) {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) :
    0<matchingLoad D (δ^2) ξ := by
  unfold matchingLoad
  positivity

/-- A scale controlled only by the displayed geometry constructs an actual
nonlinear correction of the original projection residual and recovers the
original total-field PDE on the contained disk. The multipliers stay visible. -/
theorem exists_total_solution {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hscale : δ≤admissibleScale d R r) :
    ∃ (w : ℂ → ℝ) (c₀ c₁ c₂ : ℝ),
      ContinuousOn w (closedBall ξ (δ*Real.exp T)) ∧
      (∀x∈sphere ξ (δ*Real.exp T),w x=0) ∧
      (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0 ∧
      (∀j : Bool,(∫x : ℂ,TranslationWeakProfile.corrector j δ ξ x*w x)=0) ∧
      (∀x∈closedBall ξ (δ*Real.exp T),‖w x‖≤radius δ d R r ∧
        ‖w x‖≤4*inverseConstant*residualConstant d R r*δ) ∧
      GelfandWeakEquation.WeakOn (ball ξ (δ*Real.exp T))
        (fun x => projected D (δ^2) ξ x+w x) (matchingLoad D (δ^2) ξ)
        (augmentation δ ξ c₀ c₁ c₂) ∧
      (∀x∈sphere ξ (δ*Real.exp T),projected D (δ^2) ξ x+w x=projected D (δ^2) ξ x) := by
  have hδ1 := (scale_conditions hδ hd hr hscale).1
  have hgeom := (scale_conditions hδ hd hr hscale).2.1
  let S := ProjectedCoefficient.defect hδ hδ1 hd hr hsep houter hball
  have hsource : 2*inverseConstant*‖S‖≤radius δ d R r/2 :=
    admissible_scale_source hδ hδ1 hd hr hsep houter hball hscale
  obtain ⟨w,c₀,c₁,c₂,hw,ht,hm₀,hm₁,hbound,hweak⟩ :=
    ProjectedNonlinearWeakExistence.exists_solution hδ hδ1 hd hr hsep houter hball hrT hT hgeom S hsource
  refine ⟨w,c₀,c₁,c₂,hw,ht,hm₀,hm₁,?_,?_,?_⟩
  · intro x hx
    refine ⟨(hbound x hx).1,(hbound x hx).2.trans ?_⟩
    have H := mul_le_mul_of_nonneg_left
      (ProjectedCoefficient.defect_norm hδ hδ1 hd hr hsep houter hball)
      (mul_nonneg (show (0 : ℝ)≤4 by norm_num) inverseConstant_nonneg)
    simpa only [S,mul_assoc] using H
  · exact GelfandWeakEquation.from_residual_correction hδ hδ1 hd hr hsep houter hball hrT hw
      (augmentation_continuous hδ ξ c₀ c₁ c₂).continuousOn hweak
  · intro x hx
    rw [ht x hx,add_zero]

end PDELibNextR24.GelfandResidualClosure
