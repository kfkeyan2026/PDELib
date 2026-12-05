import PDELibNextR22.Bubble.NonlinearWeakEquation
import PDELibNextR18.Bubble.NonlinearWeak
import PDELibNextR18.Bubble.NonlinearEstimates
import PDELibNextR21.Bubble.FullWeakData

/-!
# Existence in the actual nonlinear weak-solution class

Original private PDELib R22 proofs by OpenAI Codex /weak_existence_r22.
The R18 constructed fixed point supplies an actual continuous physical field,
zero circle trace, three actual planar moments, and the original nonlinear
weak PDE. The only size hypothesis is on the original weighted source. The
three source-dependent multipliers are retained; neither their vanishing nor
general-domain homogeneous Dirichlet concentration is asserted. R17 moment
functionals, R18 zero extension and nonlinear construction, and R21 physical
weak data are reused with their authorship and personal research-use notices.
-/
noncomputable section
open Real Set Metric MeasureTheory
namespace PDELibNextR22.NonlinearWeakExistence
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 WeightedSource LocalFourierSource
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16
open PDELibNextR16.FullLinear (inverseConstant)
open PDELibNextR17
open PDELibNextR18
open PDELibNextR18.NonlinearCorrection
open PDELibNextR20.AugmentedSourceFourier

/-- The actual zero extension has all three physical area moments zero,
including integrability. No fixed-point hypothesis is needed for this fact. -/
theorem constructed_moment (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1) (i : Fin 3) :
    (∫ x : ℂ, JacobiGram.weight i δ ξ x*NonlinearWeak.field D hδ ξ hball hr hT S u hu x)=0 ∧
    Integrable (fun x : ℂ => JacobiGram.weight i δ ξ x*
      NonlinearWeak.field D hδ ξ hball hr hT S u hu x) := by
  let k := kernelValue D hδ ξ hball hr hT S u hu
  have h₁ : 1≤T := by linarith [ComplementSolver.outer_ge_two hT]
  have H := MomentFunctional.moment_eq_integral i hδ ξ h₁
    ((k : DirichletSpace.Space δ T ξ) : DirichletSpace.Ambient δ T ξ)
    (v:=NonlinearWeak.field D hδ ξ hball hr hT S u hu)
    (fun _ hx => ZeroExtension.field_on δ T ξ _ hx)
  have hk : FullComplement.moments hδ ξ h₁
      ((k : DirichletSpace.Space δ T ξ) : DirichletSpace.Ambient δ T ξ)=0 := k.property
  have hi := congrFun hk i
  change MomentFunctional.moment i hδ ξ h₁
    ((k : DirichletSpace.Space δ T ξ) : DirichletSpace.Ambient δ T ξ)=0 at hi
  exact ⟨H.1.symm.trans hi,H.2⟩

theorem constructed_scale_moment (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1) :
    (∫ x : ℂ, ScaleWeakData.correctionSource δ ξ x*
      NonlinearWeak.field D hδ ξ hball hr hT S u hu x)=0 := by
  simpa [JacobiGram.weight,JacobiGram.mode,ScaleWeakData.correctionSource] using
    (constructed_moment D hδ ξ hball hr hT S u hu 0).1

theorem constructed_translation_moment (b : Bool) (D : Domain) {δ r T : ℝ}
    (hδ : 0<δ) (ξ : ℂ) (hball : closedBall ξ r⊆D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) (S u : Space D) (hu : ‖u‖≤1) :
    (∫ x : ℂ, TranslationWeakProfile.corrector b δ ξ x*
      NonlinearWeak.field D hδ ξ hball hr hT S u hu x)=0 := by
  cases b
  · simpa [JacobiGram.weight,JacobiGram.mode,TranslationWeakProfile.corrector] using
      (constructed_moment D hδ ξ hball hr hT S u hu 2).1
  · simpa [JacobiGram.weight,JacobiGram.mode,TranslationWeakProfile.corrector] using
      (constructed_moment D hδ ξ hball hr hT S u hu 1).1

/-- The R18 forcing is exactly the signed augmentation used for arbitrary
physical weak candidates, with the three computed source multipliers. -/
theorem forcing_eq (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ)
    (S Q : Space D) (hball : closedBall ξ r⊆D.region) :
    NonlinearWeakBase.forcing D hδ ξ T S Q hball=
      fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ
        (PDELibNextR13.ScaleDomain.multiplier D hδ ξ Q hball T)
        (PDELibNextR11.TranslationDomain.multiplier D hδ ξ Q hball T Real.cos)
        (PDELibNextR11.TranslationDomain.multiplier D hδ ξ Q hball T Real.sin) x := by
  funext x
  unfold NonlinearWeakBase.forcing augmentation
  ring

theorem constructed_weak (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1)
    (H : u=operator D hδ ξ hball hr hT (source D hδ ξ S u hu)) :
    NonlinearWeakEquation.WeakEquation δ ξ T
      (NonlinearWeak.field D hδ ξ hball hr hT S u hu)
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ
        (PDELibNextR13.ScaleDomain.multiplier D hδ ξ (source D hδ ξ S u hu) hball T)
        (PDELibNextR11.TranslationDomain.multiplier D hδ ξ (source D hδ ξ S u hu) hball T Real.cos)
        (PDELibNextR11.TranslationDomain.multiplier D hδ ξ (source D hδ ξ S u hu) hball T Real.sin) x) := by
  rw [←forcing_eq D hδ ξ T S (source D hδ ξ S u hu) hball]
  intro φ hφ hc hs
  exact (NonlinearWeak.physical_weak_integrable D hδ ξ hball hr hT S u hu H hφ hc hs).2.2.2

/-- Explicit source smallness constructs a physical weak correction with its
trace, moments, and quantitative bound, without assuming an inverse or PDE
solution. This is the actual local augmented disk problem. -/
theorem exists_solution (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S : Space D) (hsmall : inverseConstant*‖S‖≤radius/2) :
    ∃ (w : ℂ → ℝ) (c₀ c₁ c₂ : ℝ), Continuous w ∧
      (∀x∈sphere ξ (δ*Real.exp T),w x=0) ∧
      (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0 ∧
      (∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0) ∧
      (∀x∈closedBall ξ (δ*Real.exp T),‖w x‖≤radius ∧ ‖w x‖≤2*inverseConstant*‖S‖) ∧
      NonlinearWeakEquation.WeakEquation δ ξ T w
        (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x) := by
  obtain ⟨u,hu,H,hn,_⟩ := exists_correction D hδ ξ hball hr hT S hsmall
  let hu₁ := hu.trans radius_le_one
  let Q := source D hδ ξ S u hu₁
  refine ⟨NonlinearWeak.field D hδ ξ hball hr hT S u hu₁,
    PDELibNextR13.ScaleDomain.multiplier D hδ ξ Q hball T,
    PDELibNextR11.TranslationDomain.multiplier D hδ ξ Q hball T Real.cos,
    PDELibNextR11.TranslationDomain.multiplier D hδ ξ Q hball T Real.sin,
    NonlinearWeak.field_continuous D hδ ξ hball hr hT S u hu₁,
    fun _ hx => NonlinearWeak.field_boundary D hδ ξ hball hr hT S u hu₁ hx,
    constructed_scale_moment D hδ ξ hball hr hT S u hu₁,
    fun b => constructed_translation_moment b D hδ ξ hball hr hT S u hu₁,?_,
    constructed_weak D hδ ξ hball hr hT S u hu₁ H⟩
  intro x hx
  have hxD : x∈D.region := hball (closedBall_subset_closedBall hr hx)
  rw [NonlinearWeak.field_coordinate D hδ ξ hball hr hT S u hu₁ H ⟨x,hxD⟩]
  exact ⟨(u.norm_coe_le_norm _).trans hu,(u.norm_coe_le_norm _).trans hn⟩

/-- A nonzero actual linear response forces a genuine nonzero physical value
of the nonlinear correction inside the disk, rather than a merely nonzero
coordinate outside the PDE region. -/
theorem constructed_nonzero (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1)
    (H : u=operator D hδ ξ hball hr hT (source D hδ ξ S u hu))
    (hresponse : operator D hδ ξ hball hr hT S≠0) :
    ∃x∈closedBall ξ (δ*Real.exp T),
      NonlinearWeak.field D hδ ξ hball hr hT S u hu x≠0 := by
  by_contra hn
  push Not at hn
  apply correction_ne_zero D hδ ξ hball hr hT S u hu H hresponse
  ext x
  change u x=0
  by_cases hx : (x:ℂ)∈closedBall ξ (δ*Real.exp T)
  · rw [←NonlinearWeak.field_coordinate D hδ ξ hball hr hT S u hu H x]
    exact hn x hx
  · exact fixedpoint_off D hδ ξ hball hr hT S u hu H x hx

/-- Explicit nonvanishing of the actual linear response gives existence of
a nonzero physical nonlinear weak solution in the same small complement. -/
theorem exists_nonzero_solution (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S : Space D) (hsmall : inverseConstant*‖S‖≤radius/2)
    (hresponse : operator D hδ ξ hball hr hT S≠0) :
    ∃ (w : ℂ → ℝ) (c₀ c₁ c₂ : ℝ), Continuous w ∧
      (∀x∈sphere ξ (δ*Real.exp T),w x=0) ∧
      (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0 ∧
      (∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0) ∧
      (∀x∈closedBall ξ (δ*Real.exp T),‖w x‖≤radius ∧ ‖w x‖≤2*inverseConstant*‖S‖) ∧
      NonlinearWeakEquation.WeakEquation δ ξ T w
        (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x) ∧
      ∃x∈closedBall ξ (δ*Real.exp T),w x≠0 := by
  obtain ⟨u,hu,H,hn,_⟩ := exists_correction D hδ ξ hball hr hT S hsmall
  let hu₁ := hu.trans radius_le_one
  let Q := source D hδ ξ S u hu₁
  refine ⟨NonlinearWeak.field D hδ ξ hball hr hT S u hu₁,
    PDELibNextR13.ScaleDomain.multiplier D hδ ξ Q hball T,
    PDELibNextR11.TranslationDomain.multiplier D hδ ξ Q hball T Real.cos,
    PDELibNextR11.TranslationDomain.multiplier D hδ ξ Q hball T Real.sin,
    NonlinearWeak.field_continuous D hδ ξ hball hr hT S u hu₁,
    fun _ hx => NonlinearWeak.field_boundary D hδ ξ hball hr hT S u hu₁ hx,
    constructed_scale_moment D hδ ξ hball hr hT S u hu₁,
    fun b => constructed_translation_moment b D hδ ξ hball hr hT S u hu₁,?_,
    constructed_weak D hδ ξ hball hr hT S u hu₁ H,
    constructed_nonzero D hδ ξ hball hr hT S u hu₁ H hresponse⟩
  intro x hx
  have hxD : x∈D.region := hball (closedBall_subset_closedBall hr hx)
  rw [NonlinearWeak.field_coordinate D hδ ξ hball hr hT S u hu₁ H ⟨x,hxD⟩]
  exact ⟨(u.norm_coe_le_norm _).trans hu,(u.norm_coe_le_norm _).trans hn⟩

end PDELibNextR22.NonlinearWeakExistence
