import PDELibNextR23.Bubble.ProjectedInverse
import PDELibNextR23.Bubble.WeakPotentialShift
import PDELibNextR21.Bubble.FullWeakData
import PDELibNextR21.Bubble.WeakFourierLocal

/-!
# Physical weak data of the constructed projected-potential disk inverse

Original private PDELib R23 proofs by OpenAI Codex /projected_weakdata_r23.
The field is the actual R16 full-mode solution of the actual adjusted source
from the R23 Neumann construction. Original trace, moments, and weak PDE are
proved, not assumed. The potential is the matched general-domain projected
bubble, while the PDE region is the contained disk. Its coordinate zero
extension is not claimed to solve a global-domain PDE; interface flux remains
a separate problem. Retain inherited authorship and personal research use.
-/
noncomputable section
open Real Set Metric MeasureTheory
namespace PDELibNextR23.ProjectedWeakData
open PDELibNextR7.MovingProjection
open PDELibNextR8 WeightedSource LocalFourierSource
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16 FullLinear
open PDELibNextR18
open PDELibNextR20.AugmentedSourceFourier
open PDELibNextR22.SmoothWeakEquation

/-- The genuine projected coefficient is continuous on the physical closed disk. -/
theorem potential_continuousOn {D : Domain} {δ d r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) :
    ContinuousOn (ProjectedCoefficient.potential D δ ξ) (closedBall ξ (δ*Real.exp T)) := by
  have hc : Continuous (core (δ^2) ξ) := continuous_iff_continuousAt.mpr
    (fun z => (core_smooth (sq_pos_of_pos hδ) ξ z).continuousAt)
  have hP : ContinuousOn (projected D (δ^2) ξ) (closure D.region) :=
    (hc.continuousOn.add (regularLift_harmonic hd hsep).2).add
      (error_harmonic_bounds (sq_nonneg δ) hd hsep).1.2
  exact (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hP)).mono
    (fun _ hx => subset_closure (hball ((closedBall_subset_closedBall hrT) hx)))

def adjustedSource {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) : Space D :=
  S+ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball (ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S)

def field {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) : ℂ → ℝ :=
  fullField D hδ ξ T (adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hsmall S) hball

def forcing {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) : ℂ → ℝ :=
  fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ
    (PDELibNextR13.ScaleDomain.multiplier D hδ ξ (adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hsmall S) hball T)
    (PDELibNextR11.TranslationDomain.multiplier D hδ ξ (adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hsmall S) hball T Real.cos)
    (PDELibNextR11.TranslationDomain.multiplier D hδ ξ (adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hsmall S) hball T Real.sin) x

theorem continuousOn {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) :
    ContinuousOn (field hδ hδ1 hd hr hsep houter hball hrT hT hsmall S) (closedBall ξ (δ*Real.exp T)) :=
  fullField_continuousOn D hδ ξ _ hball hrT

theorem trace {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) :
    ∀x∈sphere ξ (δ*Real.exp T),field hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x=0 :=
  PDELibNextR21.FullWeakData.trace D hδ ξ _ hball hrT hT

theorem scale_moment {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) :
    (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*field hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x)=0 :=
  PDELibNextR21.FullWeakData.scale_moment D hδ ξ _ hball hrT hT

theorem translation_moment (b : Bool) {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) :
    (∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*field hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x)=0 :=
  PDELibNextR21.FullWeakData.translation_moment b D hδ ξ _ hball hrT hT

theorem field_coordinate {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) (x : D.region)
    (hx : (x:ℂ)∈closedBall ξ (δ*Real.exp T)) :
    field hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x :=
  (ProjectedInverse.operator_on hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x hx).symm

theorem bound {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) {x : ℂ}
    (hx : x∈closedBall ξ (δ*Real.exp T)) :
    ‖field hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x‖≤2*inverseConstant*‖S‖ := by
  have hxD : x∈D.region := hball ((closedBall_subset_closedBall hrT) hx)
  rw [field_coordinate hδ hδ1 hd hr hsep houter hball hrT hT hsmall S ⟨x,hxD⟩ hx]
  exact ((ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S).norm_coe_le_norm ⟨x,hxD⟩).trans
    (ProjectedInverse.operator_apply_bound hδ hδ1 hd hr hsep houter hball hrT hT hsmall S)

theorem physical_adjusted {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) {x : ℂ}
    (hx : x∈closedBall ξ (δ*Real.exp T)) :
    physicalData D (δ^2) ξ (adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hsmall S) x=
      physicalData D (δ^2) ξ S x+(NonlinearCoefficient.potential δ ξ x-
        ProjectedCoefficient.potential D δ ξ x)*field hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x := by
  have hxD : x∈D.region := hball ((closedBall_subset_closedBall hrT) hx)
  rw [physicalData_inside D (δ^2) ξ _ hxD,physicalData_inside D (δ^2) ξ S hxD]
  change (S ⟨x,hxD⟩+(ProjectedCoefficient.perturbation hδ hδ1 hd hr hsep houter hball
    (ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S)) ⟨x,hxD⟩)/sourceWeight (δ^2) ξ x=_
  rw [add_div]
  have H := ProjectedCoefficient.perturbation_decode hδ hδ1 hd hr hsep houter hball
    (ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S) ⟨x,hxD⟩
  change _/sourceWeight (δ^2) ξ x=_ at H
  rw [H,field_coordinate hδ hδ1 hd hr hsep houter hball hrT hT hsmall S ⟨x,hxD⟩ hx]
  rfl

theorem forcing_continuousOn {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) :
    ContinuousOn (forcing hδ hδ1 hd hr hsep houter hball hrT hT hsmall S) (closedBall ξ (δ*Real.exp T)) :=
  (PDELibNextR21.FullWeakData.source_continuousOn D hδ ξ S hball hrT).add
    (augmentation_continuous hδ ξ _ _ _).continuousOn

/-- The original projected-potential PDE holds with the original source and
three actual computed multipliers on the actual contained disk. -/
theorem weak {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) :
    C2WeakOn (ball ξ (δ*Real.exp T)) (field hδ hδ1 hd hr hsep houter hball hrT hT hsmall S)
      (ProjectedCoefficient.potential D δ ξ) (forcing hδ hδ1 hd hr hsep houter hball hrT hT hsmall S) := by
  have H := PDELibNextR21.FullWeakData.weak D hδ ξ
    (adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hsmall S) hball hrT
  have Hshift : PDELibNextR21.WeakFourierEquation.WeakEquation δ ξ T
      (field hδ hδ1 hd hr hsep houter hball hrT hT hsmall S)
      (fun x => forcing hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x+
        (NonlinearCoefficient.potential δ ξ x-ProjectedCoefficient.potential D δ ξ x)*
          field hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x) := by
    apply PDELibNextR21.WeakFourierLocal.weak_congr (fun _ _ => rfl) ?_ H
    intro x hx
    dsimp only [forcing]
    rw [physical_adjusted hδ hδ1 hd hr hsep houter hball hrT hT hsmall S hx]
    ring
  apply (WeakPotentialShift.c2_iff isOpen_ball
    ((continuousOn hδ hδ1 hd hr hsep houter hball hrT hT hsmall S).mono ball_subset_closedBall)
    (NonlinearCoefficient.potential_continuous hδ ξ).continuousOn
    ((potential_continuousOn hδ hd hsep hball hrT).mono ball_subset_closedBall)
    ((forcing_continuousOn hδ hδ1 hd hr hsep houter hball hrT hT hsmall S).mono ball_subset_closedBall)).mpr
  exact Hshift

theorem smooth_weak {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) (S : Space D) :
    SmoothWeakOn (ball ξ (δ*Real.exp T)) (field hδ hδ1 hd hr hsep houter hball hrT hT hsmall S)
      (ProjectedCoefficient.potential D δ ξ) (forcing hδ hδ1 hd hr hsep houter hball hrT hT hsmall S) := by
  intro φ hφ hc hs
  exact weak hδ hδ1 hd hr hsep houter hball hrT hT hsmall S φ (hφ.of_le (by simp)) hc hs

/-- Nontriviality of the original actual linear response gives a nonzero
physical point, not merely a coordinate value outside the PDE disk. -/
theorem nonzero {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hsmall : inverseConstant*residualConstant d R r*δ≤1/2) {S : Space D}
    (hresponse : NonlinearCorrection.operator D hδ ξ hball hrT hT S≠0) :
    ∃x∈closedBall ξ (δ*Real.exp T),field hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x≠0 := by
  by_contra hn
  push Not at hn
  apply ProjectedInverse.operator_ne_zero hδ hδ1 hd hr hsep houter hball hrT hT hsmall hresponse
  ext x
  change ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x=0
  by_cases hx : (x:ℂ)∈closedBall ξ (δ*Real.exp T)
  · rw [←field_coordinate hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x hx]
    exact hn x hx
  · exact ProjectedInverse.operator_off hδ hδ1 hd hr hsep houter hball hrT hT hsmall S x hx

end PDELibNextR23.ProjectedWeakData
