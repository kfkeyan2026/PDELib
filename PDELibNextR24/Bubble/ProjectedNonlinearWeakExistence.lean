import PDELibNextR24.Bubble.ProjectedNonlinearCorrection
import PDELibNextR24.Bubble.ProjectedNonlinearWeakEquation
import PDELibNextR23.Bubble.ProjectedWeakData

/-!
# Constructed physical nonlinear corrections for the actual projected potential

Original private PDELib R24 proofs by OpenAI Codex /root, reusing the actual
R23 projected-potential Neumann inverse, R24 exponential contraction and local
weak integral algebra. Existence assumes only explicit geometry and original
source smallness. Trace and all three physical moments are constructed.
The PDE holds on the contained disk; its three computed multipliers remain.
Inherited PDELib, Mathlib and DifferentialGeometry author credits and personal
research-use scope are retained. No publication or external transmission.
-/
noncomputable section
open Real Set Metric MeasureTheory
namespace PDELibNextR24.ProjectedNonlinearWeakExistence
open PDELibNextR7.MovingProjection
open PDELibNextR8 WeightedSource LocalFourierSource
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16 FullLinear
open PDELibNextR20.AugmentedSourceFourier
open PDELibNextR23
open ProjectedNonlinearCorrection

def adjustedSource {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S u : Space D) (hu : ‖u‖≤1) : Space D :=
  ProjectedWeakData.adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hgeom (source hδ hδ1 hd hr hsep houter hball S u hu)

def field {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S u : Space D) (hu : ‖u‖≤1) : ℂ → ℝ :=
  ProjectedWeakData.field hδ hδ1 hd hr hsep houter hball hrT hT hgeom (source hδ hδ1 hd hr hsep houter hball S u hu)

def forcing {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S u : Space D) (hu : ‖u‖≤1) : ℂ → ℝ :=
  fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ
    (PDELibNextR13.ScaleDomain.multiplier D hδ ξ (adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu) hball T)
    (PDELibNextR11.TranslationDomain.multiplier D hδ ξ (adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu) hball T Real.cos)
    (PDELibNextR11.TranslationDomain.multiplier D hδ ξ (adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu) hball T Real.sin) x

theorem continuousOn {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S u : Space D) (hu : ‖u‖≤1) :
    ContinuousOn (field hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu) (closedBall ξ (δ*Real.exp T)) :=
  ProjectedWeakData.continuousOn hδ hδ1 hd hr hsep houter hball hrT hT hgeom _

theorem trace {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S u : Space D) (hu : ‖u‖≤1) :
    ∀x∈sphere ξ (δ*Real.exp T),field hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu x=0 :=
  ProjectedWeakData.trace hδ hδ1 hd hr hsep houter hball hrT hT hgeom _

theorem scale_moment {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S u : Space D) (hu : ‖u‖≤1) :
    (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*field hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu x)=0 :=
  ProjectedWeakData.scale_moment hδ hδ1 hd hr hsep houter hball hrT hT hgeom _

theorem translation_moment (j : Bool) {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S u : Space D) (hu : ‖u‖≤1) :
    (∫x : ℂ,TranslationWeakProfile.corrector j δ ξ x*field hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu x)=0 :=
  ProjectedWeakData.translation_moment j hδ hδ1 hd hr hsep houter hball hrT hT hgeom _

theorem field_coordinate {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S u : Space D) (hu : ‖u‖≤1)
    (H : u=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom (source hδ hδ1 hd hr hsep houter hball S u hu)) (x : D.region)
    (hx : (x:ℂ)∈closedBall ξ (δ*Real.exp T)) :
    field hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu x=u x := by
  unfold field
  rw [ProjectedWeakData.field_coordinate hδ hδ1 hd hr hsep houter hball hrT hT hgeom _ x hx]
  exact (congrArg (fun q : Space D => q x) H).symm

theorem physical_source_on {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S u : Space D) (hu : ‖u‖≤1)
    (H : u=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom (source hδ hδ1 hd hr hsep houter hball S u hu)) {x : ℂ}
    (hx : x∈closedBall ξ (δ*Real.exp T)) :
    physicalData D (δ^2) ξ (source hδ hδ1 hd hr hsep houter hball S u hu) x=physicalData D (δ^2) ξ S x-
      ProjectedCoefficient.potential D δ ξ x*(Real.exp (field hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu x)-1-field hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu x) := by
  have hxD := hball ((closedBall_subset_closedBall hrT) hx)
  rw [physicalData_inside D (δ^2) ξ _ hxD,physicalData_inside D (δ^2) ξ S hxD,
    source_decode hδ hδ1 hd hr hsep houter hball S u hu ⟨x,hxD⟩,field_coordinate hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu H ⟨x,hxD⟩ hx]

theorem constructed_weak {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S u : Space D) (hu : ‖u‖≤1)
    (H : u=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom (source hδ hδ1 hd hr hsep houter hball S u hu)) :
    ProjectedNonlinearWeakEquation.WeakEquation D δ ξ T (field hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu)
      (forcing hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu) := by
  have hw := (continuousOn hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu).mono ball_subset_closedBall
  have hV := (ProjectedWeakData.potential_continuousOn hδ hd hsep hball hrT).mono ball_subset_closedBall
  have hF : ContinuousOn (forcing hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu) (ball ξ (δ*Real.exp T)) :=
    ((PDELibNextR21.FullWeakData.source_continuousOn D hδ ξ S hball hrT).add
      (augmentation_continuous hδ ξ _ _ _).continuousOn).mono ball_subset_closedBall
  apply (ProjectedNonlinearWeakEquation.smooth_iff_linearized isOpen_ball hw hV hF).mpr
  apply ProjectedNonlinearWeakEquation.linear_load_congr ?_
    (ProjectedWeakData.smooth_weak hδ hδ1 hd hr hsep houter hball hrT hT hgeom (source hδ hδ1 hd hr hsep houter hball S u hu))
  intro x hx
  dsimp only [ProjectedWeakData.forcing,forcing,adjustedSource]
  rw [physical_source_on hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu H (ball_subset_closedBall hx)]
  unfold PDELibNextR7.Nonlinear.Exponential.remainder
  ring

theorem constructed_nonzero {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) (S u : Space D) (hu : ‖u‖≤1)
    (H : u=ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom (source hδ hδ1 hd hr hsep houter hball S u hu))
    (hresponse : ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom S≠0) :
    ∃x∈closedBall ξ (δ*Real.exp T),field hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu x≠0 := by
  by_contra hn
  push Not at hn
  apply correction_ne_zero hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu H hresponse
  ext x
  change u x=0
  by_cases hx : (x:ℂ)∈closedBall ξ (δ*Real.exp T)
  · rw [←field_coordinate hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu H x hx]
    exact hn x hx
  · rw [H]
    exact ProjectedInverse.operator_off hδ hδ1 hd hr hsep houter hball hrT hT hgeom _ x hx

/-- The actual small original source produces a physical nonlinear weak correction. -/
theorem exists_solution {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2)
    (S : Space D) (hsource : 2*inverseConstant*‖S‖≤radius δ d R r/2) :
    ∃ (w : ℂ → ℝ) (c₀ c₁ c₂ : ℝ),
      ContinuousOn w (closedBall ξ (δ*Real.exp T)) ∧
      (∀x∈sphere ξ (δ*Real.exp T),w x=0) ∧
      (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0 ∧
      (∀j : Bool,(∫x : ℂ,TranslationWeakProfile.corrector j δ ξ x*w x)=0) ∧
      (∀x∈closedBall ξ (δ*Real.exp T),‖w x‖≤radius δ d R r ∧ ‖w x‖≤4*inverseConstant*‖S‖) ∧
      ProjectedNonlinearWeakEquation.WeakEquation D δ ξ T w
        (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x) := by
  obtain ⟨u,hu,H,hn,_⟩ := exists_correction hδ hδ1 hd hr hsep houter hball hrT hT hgeom S hsource
  let hu₁ := hu.trans (radius_le_one (R:=R) hδ hd hr)
  let Q := adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu₁
  refine ⟨field hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu₁,
    PDELibNextR13.ScaleDomain.multiplier D hδ ξ Q hball T,
    PDELibNextR11.TranslationDomain.multiplier D hδ ξ Q hball T Real.cos,
    PDELibNextR11.TranslationDomain.multiplier D hδ ξ Q hball T Real.sin,
    continuousOn hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu₁,trace hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu₁,
    scale_moment hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu₁,fun j => translation_moment j hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu₁,?_,
    constructed_weak hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu₁ H⟩
  intro x hx
  have hxD := hball ((closedBall_subset_closedBall hrT) hx)
  rw [field_coordinate hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu₁ H ⟨x,hxD⟩ hx]
  exact ⟨(u.norm_coe_le_norm _).trans hu,(u.norm_coe_le_norm _).trans hn⟩

/-- The actual small original source produces a physical nonlinear weak correction. -/
theorem exists_nonzero_solution {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2)
    (S : Space D) (hsource : 2*inverseConstant*‖S‖≤radius δ d R r/2)
    (hresponse : ProjectedInverse.operator hδ hδ1 hd hr hsep houter hball hrT hT hgeom S≠0) :
    ∃ (w : ℂ → ℝ) (c₀ c₁ c₂ : ℝ),
      ContinuousOn w (closedBall ξ (δ*Real.exp T)) ∧
      (∀x∈sphere ξ (δ*Real.exp T),w x=0) ∧
      (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0 ∧
      (∀j : Bool,(∫x : ℂ,TranslationWeakProfile.corrector j δ ξ x*w x)=0) ∧
      (∀x∈closedBall ξ (δ*Real.exp T),‖w x‖≤radius δ d R r ∧ ‖w x‖≤4*inverseConstant*‖S‖) ∧
      ProjectedNonlinearWeakEquation.WeakEquation D δ ξ T w
        (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x) ∧
      (∃x∈closedBall ξ (δ*Real.exp T),w x≠0) := by
  obtain ⟨u,hu,H,hn,_⟩ := exists_correction hδ hδ1 hd hr hsep houter hball hrT hT hgeom S hsource
  let hu₁ := hu.trans (radius_le_one (R:=R) hδ hd hr)
  let Q := adjustedSource hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu₁
  refine ⟨field hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu₁,
    PDELibNextR13.ScaleDomain.multiplier D hδ ξ Q hball T,
    PDELibNextR11.TranslationDomain.multiplier D hδ ξ Q hball T Real.cos,
    PDELibNextR11.TranslationDomain.multiplier D hδ ξ Q hball T Real.sin,
    continuousOn hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu₁,trace hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu₁,
    scale_moment hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu₁,fun j => translation_moment j hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu₁,?_,
    constructed_weak hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu₁ H,
    constructed_nonzero hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu₁ H hresponse⟩
  intro x hx
  have hxD := hball ((closedBall_subset_closedBall hrT) hx)
  rw [field_coordinate hδ hδ1 hd hr hsep houter hball hrT hT hgeom S u hu₁ H ⟨x,hxD⟩ hx]
  exact ⟨(u.norm_coe_le_norm _).trans hu,(u.norm_coe_le_norm _).trans hn⟩

end PDELibNextR24.ProjectedNonlinearWeakExistence
