import PDELibNextR24.Bubble.ProjectedNonlinearWeakEquation
import PDELibNextR24.Bubble.ProjectedNonlinearCorrection
import PDELibNextR23.Bubble.ProjectedWeakEstimates

/-!
# From the original nonlinear projected-potential weak PDE to its actual inverse

Original private PDELib R24 proofs, 2026, by OpenAI Codex /weak_r24.
The candidate coordinate is the actual zero extension of its physical field.
Its nonlinear source is decoded pointwise before the true weak-PDE
linearization and R23 inverse identification are applied. A fixed point,
inverse formula, or solution estimate is not a candidate hypothesis. The
three multiplier values remain those of the genuine adjusted source.
This is the contained-disk augmented problem; no whole-domain extension or
vanishing of the multipliers is asserted. Retain all inherited authorship
and the personal research-use restriction.
-/
noncomputable section
open Real Set Metric MeasureTheory
namespace PDELibNextR24.ProjectedNonlinearWeakCandidate
open PDELibNextR7.MovingProjection
open PDELibNextR7.Nonlinear.Exponential
open PDELibNextR8 WeightedSource LocalFourierSource
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16 FullLinear
open PDELibNextR20.AugmentedSourceFourier
open PDELibNextR22 WeakCandidate
open PDELibNextR23
open ProjectedNonlinearCorrection

/-- The physical amplitude bound proves the original coordinate norm bound. -/
theorem coordinate_radius {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hr : 0<r) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T),w x=0)
    (hsmall : ∀x∈closedBall ξ (δ*Real.exp T),|w x|≤radius δ d R r) :
    ‖coordinate D δ T ξ hw htrace‖≤radius δ d R r :=
  coordinate_norm_le D δ T ξ hw htrace (radius_pos (R:=R) hδ hd hr).le
    (fun x hx => by simpa only [Real.norm_eq_abs] using hsmall x hx)

/-- The actual nonlinear load decodes to the true physical exponential remainder. -/
theorem source_decode_on {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (S : Space D) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T),w x=0)
    (hcoord : ‖coordinate D δ T ξ hw htrace‖≤1)
    (x : D.region) (hx : (x:ℂ)∈closedBall ξ (δ*Real.exp T)) :
    decode D (δ^2) ξ (source hδ hδ1 hd hr hsep houter hball S (coordinate D δ T ξ hw htrace) hcoord) x=
      decode D (δ^2) ξ S x-ProjectedCoefficient.potential D δ ξ x*remainder (w x) := by
  rw [ProjectedNonlinearCorrection.source_decode,coordinate_on D δ T ξ hw htrace x hx]
  rfl

/-- The original physical load on the entire closed disk, including its boundary. -/
theorem source_physical_on {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r)
    (S : Space D) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T),w x=0)
    (hcoord : ‖coordinate D δ T ξ hw htrace‖≤1)
    {x : ℂ} (hx : x∈closedBall ξ (δ*Real.exp T)) :
    physicalData D (δ^2) ξ (source hδ hδ1 hd hr hsep houter hball S (coordinate D δ T ξ hw htrace) hcoord) x=
      physicalData D (δ^2) ξ S x-ProjectedCoefficient.potential D δ ξ x*remainder (w x) := by
  have hxD := hball (closedBall_subset_closedBall hrT hx)
  rw [physicalData_inside D (δ^2) ξ _ hxD,physicalData_inside D (δ^2) ξ S hxD]
  exact source_decode_on hδ hδ1 hd hr hsep houter hball S hw htrace hcoord ⟨x,hxD⟩ hx

/-- Integral algebra derives the genuine projected linear weak equation with
its actual source. No fixed-point premise is introduced. -/
theorem linearized {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r)
    {c₀ c₁ c₂ : ℝ} (S : Space D) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T),w x=0)
    (hcoord : ‖coordinate D δ T ξ hw htrace‖≤1)
    (hPDE : ProjectedNonlinearWeakEquation.WeakEquation D δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x)) :
    SmoothWeakEquation.SmoothWeakOn (ball ξ (δ*Real.exp T)) w
      (ProjectedCoefficient.potential D δ ξ)
      (fun x => physicalData D (δ^2) ξ (source hδ hδ1 hd hr hsep houter hball S (coordinate D δ T ξ hw htrace) hcoord) x+augmentation δ ξ c₀ c₁ c₂ x) := by
  have hF := (PDELibNextR21.FullWeakData.source_continuousOn D hδ ξ S hball hrT).add
    (augmentation_continuous hδ ξ c₀ c₁ c₂).continuousOn
  have H := ProjectedNonlinearWeakEquation.linearize hδ hd hsep hball hrT hw hF hPDE
  apply ProjectedNonlinearWeakEquation.linear_load_congr ?_ H
  intro x hx
  dsimp only [Pi.add_apply]
  rw [source_physical_on hδ hδ1 hd hr hsep houter hball hrT S hw htrace hcoord
    (ball_subset_closedBall hx)]
  ring

/-- The true nonlinear weak candidate determines the actual fixed point,
all three computed augmentation coefficients and the constructed physical field. -/
theorem identify {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2)
    {c₀ c₁ c₂ : ℝ} (S : Space D) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T),w x=0)
    (hcoord : ‖coordinate D δ T ξ hw htrace‖≤1)
    (hm₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hm₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hPDE : ProjectedNonlinearWeakEquation.WeakEquation D δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x)) :
    coordinate D δ T ξ hw htrace=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall
      (source hδ hδ1 hd hr hsep houter hball S (coordinate D δ T ξ hw htrace) hcoord) ∧
    c₀=PDELibNextR13.ScaleDomain.multiplier D hδ ξ
      (ProjectedWeakData.adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hsmall
        (source hδ hδ1 hd hr hsep houter hball S (coordinate D δ T ξ hw htrace) hcoord)) hball T ∧
    c₁=PDELibNextR11.TranslationDomain.multiplier D hδ ξ
      (ProjectedWeakData.adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hsmall
        (source hδ hδ1 hd hr hsep houter hball S (coordinate D δ T ξ hw htrace) hcoord)) hball T Real.cos ∧
    c₂=PDELibNextR11.TranslationDomain.multiplier D hδ ξ
      (ProjectedWeakData.adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hsmall
        (source hδ hδ1 hd hr hsep houter hball S (coordinate D δ T ξ hw htrace) hcoord)) hball T Real.sin ∧
    ∀x∈closedBall ξ (δ*Real.exp T),
      w x=ProjectedWeakData.field hδ hδ1 hd hr hsep houter hball hrT hT hsmall
        (source hδ hδ1 hd hr hsep houter hball S (coordinate D δ T ξ hw htrace) hcoord) x ∧
      ‖w x‖≤2*inverseConstant*‖source hδ hδ1 hd hr hsep houter hball S (coordinate D δ T ξ hw htrace) hcoord‖ := by
  exact ProjectedWeakEstimates.identify_smooth hδ hδ1 hd hr hsep houter hball hrT hT hsmall
    (source hδ hδ1 hd hr hsep houter hball S (coordinate D δ T ξ hw htrace) hcoord) hw htrace hm₀ hm₁
    (linearized hδ hδ1 hd hr hsep houter hball hrT S hw htrace hcoord hPDE)

/-- The inverse representation is a conclusion of the original physical PDE. -/
theorem fixedpoint {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2)
    {c₀ c₁ c₂ : ℝ} (S : Space D) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T),w x=0)
    (hcoord : ‖coordinate D δ T ξ hw htrace‖≤1)
    (hm₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hm₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hPDE : ProjectedNonlinearWeakEquation.WeakEquation D δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x)) :
    coordinate D δ T ξ hw htrace=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall
      (source hδ hδ1 hd hr hsep houter hball S (coordinate D δ T ξ hw htrace) hcoord) :=
  (identify hδ hδ1 hd hr hsep houter hball hrT hT hsmall S hw htrace hcoord hm₀ hm₁ hPDE).1

end PDELibNextR24.ProjectedNonlinearWeakCandidate
