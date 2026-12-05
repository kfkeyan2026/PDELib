import PDELibNextR23.Bubble.ProjectedWeakData
import PDELibNextR23.Bubble.WeakPotentialShift
import PDELibNextR22.Bubble.WeakCandidate
import PDELibNextR21.Bubble.FullWeakIdentification
import PDELibNextR21.Bubble.WeakFourierLocal

/-!
# Identification of arbitrary weak candidates for the actual projected potential

Original private PDELib R23 proofs by OpenAI Codex /root. The actual weak PDE
is changed by a proved integral identity to the whole-bubble PDE with the
actual residual multiplier source. No inverse representation or candidate
fixed point is assumed. The original three moments and disk boundary are
retained. This is a contained-disk theorem, not a general-domain weak inverse;
zero extension is only a coordinate device. Inherited author and personal
research-use notices remain applicable.
-/
noncomputable section
open Real Set Metric MeasureTheory
namespace PDELibNextR23.ProjectedWeakCandidate
open PDELibNextR7.MovingProjection (Domain Separated residualConstant)
open PDELibNextR8 LocalFourierSource
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16 FullLinear
open PDELibNextR18
open PDELibNextR20.AugmentedSourceFourier
open PDELibNextR22 WeakCandidate

/-- The actual source shift is decoded on the physical disk before using a PDE. -/
theorem source_on {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (S : WeightedSource.Space D) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T),w x=0) {x : ℂ} (hx : x∈closedBall ξ (δ*Real.exp T)) :
    physicalData D (δ^2) ξ
      (S+ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball
        (coordinate D δ T ξ hw htrace)) x=
      physicalData D (δ^2) ξ S x+
        (NonlinearCoefficient.potential δ ξ x-ProjectedCoefficient.potential D δ ξ x)*w x := by
  have hxD := hball ((closedBall_subset_closedBall hrT) hx)
  rw [physicalData_inside D (δ^2) ξ _ hxD,physicalData_inside D (δ^2) ξ S hxD]
  change (S ⟨x,hxD⟩+ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball
    (coordinate D δ T ξ hw htrace) ⟨x,hxD⟩)/PDELibNextR7.MovingProjection.sourceWeight (δ^2) ξ x=_
  rw [add_div]
  change WeightedSource.decode D (δ^2) ξ S ⟨x,hxD⟩+
    WeightedSource.decode D (δ^2) ξ (ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball
      (coordinate D δ T ξ hw htrace)) ⟨x,hxD⟩=_
  rw [ProjectedCoefficient.perturbation_decode,coordinate_on D δ T ξ hw htrace ⟨x,hxD⟩ hx]

/-- The original matched-potential weak PDE yields the actual whole-bubble
weak PDE with the original residual-multiplied coordinate source. -/
theorem linearized {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) {c₀ c₁ c₂ : ℝ} (S : WeightedSource.Space D) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T),w x=0)
    (hPDE : SmoothWeakEquation.C2WeakOn (ball ξ (δ*Real.exp T)) w
      (ProjectedCoefficient.potential D δ ξ)
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x)) :
    PDELibNextR21.WeakFourierEquation.WeakEquation δ ξ T w
      (fun x => physicalData D (δ^2) ξ
        (S+ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball
          (coordinate D δ T ξ hw htrace)) x+augmentation δ ξ c₀ c₁ c₂ x) := by
  have hF := (PDELibNextR21.FullWeakData.source_continuousOn D hδ ξ S hball hrT).add
    (augmentation_continuous hδ ξ c₀ c₁ c₂).continuousOn
  have hV : ContinuousOn (NonlinearCoefficient.potential δ ξ) (ball ξ (δ*Real.exp T)) :=
    (NonlinearCoefficient.potential_continuous hδ ξ).continuousOn
  have hP := ProjectedWeakData.potential_continuousOn hδ hd hsep hball hrT
  have H := (WeakPotentialShift.c2_iff isOpen_ball
    (hw.mono ball_subset_closedBall) hV (hP.mono ball_subset_closedBall)
    (hF.mono ball_subset_closedBall)).mp hPDE
  apply PDELibNextR21.WeakFourierLocal.weak_congr (fun _ _ => rfl) ?_ H
  intro x hx
  dsimp only [Pi.add_apply]
  rw [source_on hδ hδ1 hd hr hsep houter hball hrT S hw htrace hx]
  ring

/-- A physical weak candidate automatically satisfies the exact Neumann
coordinate equation; its derivation does not use a small-norm premise. -/
theorem fixedpoint {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T) {c₀ c₁ c₂ : ℝ} (S : WeightedSource.Space D) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T),w x=0)
    (hm₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hm₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hPDE : SmoothWeakEquation.C2WeakOn (ball ξ (δ*Real.exp T)) w
      (ProjectedCoefficient.potential D δ ξ)
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x)) :
    coordinate D δ T ξ hw htrace=NonlinearCorrection.operator D hδ ξ hball hrT hT
      (S+ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball
        (coordinate D δ T ξ hw htrace)) := by
  obtain ⟨_,_,_,hfield⟩ := PDELibNextR21.FullWeakIdentification.unique D hδ ξ
    (S+ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball
      (coordinate D δ T ξ hw htrace)) hball hrT hT hw htrace hm₀ hm₁
    (linearized hδ hδ1 hd hr hsep houter hball hrT S hw htrace hPDE)
  ext x
  change coordinate D δ T ξ hw htrace x=ZeroExtension.operator D δ T ξ
    (PDELibNextR17.ComplementSolver.dirichletOperator D hδ ξ hball hrT hT
      (S+ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball
        (coordinate D δ T ξ hw htrace))) x
  by_cases hx : (x:ℂ)∈closedBall ξ (δ*Real.exp T)
  · rw [coordinate_on D δ T ξ hw htrace x hx,ZeroExtension.operator_apply_on D δ T ξ _ x hx]
    exact (hfield x hx).1
  · rw [coordinate_off D δ T ξ hw htrace x hx,ZeroExtension.operator_apply_off D δ T ξ _ x hx]

/-- The actual original projected-potential weak candidate determines the
constructed inverse and all three original moment multipliers. -/
theorem identify {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) {c₀ c₁ c₂ : ℝ} (S : WeightedSource.Space D) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T),w x=0)
    (hm₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hm₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hPDE : SmoothWeakEquation.C2WeakOn (ball ξ (δ*Real.exp T)) w
      (ProjectedCoefficient.potential D δ ξ)
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x)) :
    coordinate D δ T ξ hw htrace=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S ∧
    c₀=PDELibNextR13.ScaleDomain.multiplier D hδ ξ
      (ProjectedWeakData.adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hsmall S) hball T ∧
    c₁=PDELibNextR11.TranslationDomain.multiplier D hδ ξ
      (ProjectedWeakData.adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hsmall S) hball T Real.cos ∧
    c₂=PDELibNextR11.TranslationDomain.multiplier D hδ ξ
      (ProjectedWeakData.adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hsmall S) hball T Real.sin ∧
    ∀x∈closedBall ξ (δ*Real.exp T),
      w x=ProjectedWeakData.field hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x ∧
      ‖w x‖≤2*inverseConstant*‖S‖ := by
  have heq := (ProjectedInverse.operator_eq_iff hδ hδ1 hd hr hsep houter hball hrT hT hsmall).mpr
    (fixedpoint hδ hδ1 hd hr hsep houter hball hrT hT S hw htrace hm₀ hm₁ hPDE)
  have H := PDELibNextR21.FullWeakIdentification.unique D hδ ξ
    (S+ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball
      (coordinate D δ T ξ hw htrace)) hball hrT hT hw htrace hm₀ hm₁
    (linearized hδ hδ1 hd hr hsep houter hball hrT S hw htrace hPDE)
  rw [heq] at H
  refine ⟨heq,H.1,H.2.1,H.2.2.1,?_⟩
  intro x hx
  have hxD := hball ((closedBall_subset_closedBall hrT) hx)
  refine ⟨(H.2.2.2 x hx).1,?_⟩
  rw [←coordinate_on D δ T ξ hw htrace ⟨x,hxD⟩ hx,heq]
  exact ((ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S).norm_coe_le_norm _).trans
    (ProjectedInverse.operator_apply_bound hδ hδ1 hd hr hsep houter hball hrT hT hsmall S)

end PDELibNextR23.ProjectedWeakCandidate
