import PDELibNextR23.Bubble.ProjectedWeakCandidate

/-!
# Physical uniqueness and estimates for the constructed projected disk inverse

Original private PDELib R23 proof by OpenAI Codex /root. The conventional
smooth-test weak equation is the only PDE premise for arbitrary candidates.
The smallness is an explicit geometric scale condition, not a norm bound on
the unknown candidate or original source. Results retain the true disk trace
and three actual area moments. All inherited attribution and private research
use remain; no whole-domain weak equation for a zero extension is asserted.
-/
noncomputable section
open Real Set Metric MeasureTheory
namespace PDELibNextR23.ProjectedWeakEstimates
open PDELibNextR7.MovingProjection (Domain Separated residualConstant)
open PDELibNextR8 LocalFourierSource
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16 FullLinear
open PDELibNextR18
open PDELibNextR20.AugmentedSourceFourier
open PDELibNextR22 WeakCandidate

/-- Conventional smooth tests suffice to identify every actual weak candidate. -/
theorem identify_smooth {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) {c₀ c₁ c₂ : ℝ} (S : WeightedSource.Space D) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T),w x=0)
    (hm₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hm₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hPDE : SmoothWeakEquation.SmoothWeakOn (ball ξ (δ*Real.exp T)) w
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
  have hF := (PDELibNextR21.FullWeakData.source_continuousOn D hδ ξ S hball hrT).add
    (augmentation_continuous hδ ξ c₀ c₁ c₂).continuousOn
  have hP := ProjectedWeakData.potential_continuousOn hδ hd hsep hball hrT
  have H := (SmoothWeakEquation.smooth_iff_c2 isOpen_ball (hw.mono ball_subset_closedBall)
    (hP.mono ball_subset_closedBall) (hF.mono ball_subset_closedBall)).mp hPDE
  exact ProjectedWeakCandidate.identify hδ hδ1 hd hr hsep houter hball hrT hT hsmall
    S hw htrace hm₀ hm₁ H

/-- The same original source fixes all three multipliers and the physical
field; no candidate amplitude bound is required. -/
theorem same_source {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) {c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} (S : WeightedSource.Space D) {w v : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (hv : ContinuousOn v (closedBall ξ (δ*Real.exp T)))
    (htw : ∀x∈sphere ξ (δ*Real.exp T),w x=0)
    (htv : ∀x∈sphere ξ (δ*Real.exp T),v x=0)
    (hmw₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hmw₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hmv₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*v x)=0)
    (hmv₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*v x)=0)
    (hPw : SmoothWeakEquation.SmoothWeakOn (ball ξ (δ*Real.exp T)) w
      (ProjectedCoefficient.potential D δ ξ)
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x))
    (hPv : SmoothWeakEquation.SmoothWeakOn (ball ξ (δ*Real.exp T)) v
      (ProjectedCoefficient.potential D δ ξ)
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ d₀ d₁ d₂ x)) :
    c₀=d₀ ∧ c₁=d₁ ∧ c₂=d₂ ∧ ∀x∈closedBall ξ (δ*Real.exp T),w x=v x := by
  have H := identify_smooth hδ hδ1 hd hr hsep houter hball hrT hT hsmall S hw htw hmw₀ hmw₁ hPw
  have K := identify_smooth hδ hδ1 hd hr hsep houter hball hrT hT hsmall S hv htv hmv₀ hmv₁ hPv
  exact ⟨H.2.1.trans K.2.1.symm,H.2.2.1.trans K.2.2.1.symm,
    H.2.2.2.1.trans K.2.2.2.1.symm,
    fun x hx => ((H.2.2.2.2 x hx).1).trans ((K.2.2.2.2 x hx).1).symm⟩

/-- Uniform physical source stability for arbitrary conventional weak candidates. -/
theorem pointwise_stability {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) {c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} (S Q : WeightedSource.Space D) {w v : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (hv : ContinuousOn v (closedBall ξ (δ*Real.exp T)))
    (htw : ∀x∈sphere ξ (δ*Real.exp T),w x=0)
    (htv : ∀x∈sphere ξ (δ*Real.exp T),v x=0)
    (hmw₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hmw₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hmv₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*v x)=0)
    (hmv₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*v x)=0)
    (hPw : SmoothWeakEquation.SmoothWeakOn (ball ξ (δ*Real.exp T)) w
      (ProjectedCoefficient.potential D δ ξ)
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x))
    (hPv : SmoothWeakEquation.SmoothWeakOn (ball ξ (δ*Real.exp T)) v
      (ProjectedCoefficient.potential D δ ξ)
      (fun x => physicalData D (δ^2) ξ Q x+augmentation δ ξ d₀ d₁ d₂ x)) :
    ∀x∈closedBall ξ (δ*Real.exp T),|w x-v x|≤2*inverseConstant*‖S-Q‖ := by
  have H := identify_smooth hδ hδ1 hd hr hsep houter hball hrT hT hsmall S hw htw hmw₀ hmw₁ hPw
  have K := identify_smooth hδ hδ1 hd hr hsep houter hball hrT hT hsmall Q hv htv hmv₀ hmv₁ hPv
  intro x hx
  have hxD := hball ((closedBall_subset_closedBall hrT) hx)
  have e : (ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S-
      ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall Q) ⟨x,hxD⟩=w x-v x := by
    change ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S ⟨x,hxD⟩-
      ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall Q ⟨x,hxD⟩=_
    rw [←H.1,←K.1,coordinate_on D δ T ξ hw htw ⟨x,hxD⟩ hx,
      coordinate_on D δ T ξ hv htv ⟨x,hxD⟩ hx]
  rw [←Real.norm_eq_abs,←e]
  exact ((ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S-
    ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall Q).norm_coe_le_norm _).trans
    (ProjectedInverse.operator_stability hδ hδ1 hd hr hsep houter hball hrT hT hsmall S Q)

end PDELibNextR23.ProjectedWeakEstimates
