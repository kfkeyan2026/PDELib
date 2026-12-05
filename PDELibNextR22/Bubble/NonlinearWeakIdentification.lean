import PDELibNextR22.Bubble.NonlinearWeakEquation
import PDELibNextR22.Bubble.WeakCandidateSource
import PDELibNextR21.Bubble.FullWeakIdentification
import PDELibNextR21.Bubble.WeakFourierLocal

/-!
# Actual nonlinear weak candidates determine the R18 fixed point

Original private PDELib R22 proofs, 2026, by OpenAI Codex (contributor nonlinear_weak_r22). The nonlinear weak equation is converted by proved
integral algebra to the R21 linear weak equation with the actual R18 encoded
source. R21 identifies the field and all three actual multipliers. Equality
inside and outside the disk then proves the original coordinate fixed-point
equation. No candidate fixed point, inverse, or representation is assumed.
This is the contained disk / whole-bubble setting, not a general-domain
projected-bubble construction or a proof that reduced multipliers vanish.
All inherited authorship and private research-use restrictions are retained.
-/
noncomputable section
open Real Set Metric MeasureTheory
namespace PDELibNextR22.NonlinearWeakIdentification
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 LocalFourierSource
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16 FullLinear
open PDELibNextR17
open PDELibNextR18 NonlinearCorrection
open PDELibNextR20.AugmentedSourceFourier
open WeakCandidate

/-- The physical nonlinear PDE yields the actual R21 weak equation with the
original weighted nonlinear source and the same three actual multipliers. -/
theorem linearized (D : Domain) {δ r T c₀ c₁ c₂ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r⊆D.region)
    (hr : δ*Real.exp T≤r) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), w x=0)
    (hcoord : ‖coordinate D δ T ξ hw htrace‖≤1)
    (hPDE : NonlinearWeakEquation.WeakEquation δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x)) :
    PDELibNextR21.WeakFourierEquation.WeakEquation δ ξ T w
      (fun x => physicalData D (δ^2) ξ
        (source D hδ ξ S (coordinate D δ T ξ hw htrace) hcoord) x+
        augmentation δ ξ c₀ c₁ c₂ x) := by
  have hF := (PDELibNextR21.FullWeakData.source_continuousOn D hδ ξ S hball hr).add
    (augmentation_continuous hδ ξ c₀ c₁ c₂).continuousOn
  have hlin := NonlinearWeakEquation.linearize hδ ξ hw hF hPDE
  apply PDELibNextR21.WeakFourierLocal.weak_congr (fun _ _ => rfl) ?_ hlin
  intro x hx
  dsimp only [Pi.add_apply]
  rw [WeakCandidate.source_physical_on D hδ ξ hw htrace S hcoord
    ((closedBall_subset_closedBall hr).trans hball) hx]
  ring

/-- The actual continuous weak candidate, its original zero-extension
coordinate, and all three physical multipliers are identified. -/
theorem identify (D : Domain) {δ r T c₀ c₁ c₂ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r⊆D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), w x=0)
    (hcoord : ‖coordinate D δ T ξ hw htrace‖≤1)
    (hm₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hm₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hPDE : NonlinearWeakEquation.WeakEquation δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x)) :
    coordinate D δ T ξ hw htrace=operator D hδ ξ hball hr hT
      (source D hδ ξ S (coordinate D δ T ξ hw htrace) hcoord) ∧
    c₀=PDELibNextR13.ScaleDomain.multiplier D hδ ξ
      (source D hδ ξ S (coordinate D δ T ξ hw htrace) hcoord) hball T ∧
    c₁=PDELibNextR11.TranslationDomain.multiplier D hδ ξ
      (source D hδ ξ S (coordinate D δ T ξ hw htrace) hcoord) hball T Real.cos ∧
    c₂=PDELibNextR11.TranslationDomain.multiplier D hδ ξ
      (source D hδ ξ S (coordinate D δ T ξ hw htrace) hcoord) hball T Real.sin ∧
    ∀x∈closedBall ξ (δ*Real.exp T),
      w x=fullField D hδ ξ T
        (source D hδ ξ S (coordinate D δ T ξ hw htrace) hcoord) hball x ∧
      ‖w x‖ ≤ inverseConstant*‖source D hδ ξ S (coordinate D δ T ξ hw htrace) hcoord‖ := by
  obtain ⟨h₀,h₁,h₂,hfield⟩ := PDELibNextR21.FullWeakIdentification.unique D hδ ξ
    (source D hδ ξ S (coordinate D δ T ξ hw htrace) hcoord)
    hball hr hT hw htrace hm₀ hm₁
    (linearized D hδ ξ S hball hr hw htrace hcoord hPDE)
  refine ⟨?_,h₀,h₁,h₂,hfield⟩
  ext x
  change coordinate D δ T ξ hw htrace x=
    ZeroExtension.operator D δ T ξ
      (ComplementSolver.dirichletOperator D hδ ξ hball hr hT
        (source D hδ ξ S (coordinate D δ T ξ hw htrace) hcoord)) x
  by_cases hx : (x:ℂ)∈closedBall ξ (δ*Real.exp T)
  · rw [coordinate_on D δ T ξ hw htrace x hx,
      ZeroExtension.operator_apply_on D δ T ξ _ x hx]
    exact (hfield x hx).1
  · rw [coordinate_off D δ T ξ hw htrace x hx,
      ZeroExtension.operator_apply_off D δ T ξ _ x hx]

/-- A genuine nonlinear weak solution gives the original fixed-point
equation. This direction has no supplied fixed-point hypothesis. -/
theorem fixedpoint (D : Domain) {δ r T c₀ c₁ c₂ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r⊆D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), w x=0)
    (hcoord : ‖coordinate D δ T ξ hw htrace‖≤1)
    (hm₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hm₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hPDE : NonlinearWeakEquation.WeakEquation δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x)) :
    coordinate D δ T ξ hw htrace=operator D hδ ξ hball hr hT
      (source D hδ ξ S (coordinate D δ T ξ hw htrace) hcoord) :=
  (identify D hδ ξ S hball hr hT hw htrace hcoord hm₀ hm₁ hPDE).1

end PDELibNextR22.NonlinearWeakIdentification
