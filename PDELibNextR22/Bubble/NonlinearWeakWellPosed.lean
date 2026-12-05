import PDELibNextR22.Bubble.NonlinearWeakExistence
import PDELibNextR22.Bubble.NonlinearWeakEstimates
import PDELibNextR22.Bubble.SmoothNonlinearWeakEquation

/-!
# Existence and uniqueness for the actual augmented nonlinear disk problem

Original private PDELib R22 proofs by OpenAI Codex /weak_existence_r22.
The only analytic existence input is smallness of the original weighted
source. Uniqueness quantifies over physical candidates continuous only on the
closed disk, tested against conventional compact C∞ functions. Their actual
zero trace, three moments, and pointwise smallness suffice; neither a fixed
point nor an inverse representation is assumed. All three augmentation
coefficients are determined. Reuses the R22 implementations of /root,
/nonlinear_weak_r22, /candidate_r22 and /smooth_tests_r22, with all inherited
PDELib, Mathlib and DifferentialGeometry authorship and private-use notices.
The disk and whole-bubble potential remain explicit; general-domain Robin
closure and vanishing of the three multipliers are not conclusions.
-/
noncomputable section
open Real Set Metric MeasureTheory
namespace PDELibNextR22.NonlinearWeakWellPosed
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 WeightedSource LocalFourierSource
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16
open PDELibNextR16.FullLinear (inverseConstant)
open PDELibNextR18.NonlinearCorrection
open PDELibNextR20.AugmentedSourceFourier

/-- Conventional smooth tests suffice for uniqueness of both the physical
field and all three augmentation coefficients. -/
theorem same_source (D : Domain) {δ r T c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : Space D) (hball : closedBall ξ r⊆D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) {w v : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (hv : ContinuousOn v (closedBall ξ (δ*Real.exp T)))
    (htw : ∀x∈sphere ξ (δ*Real.exp T),w x=0)
    (htv : ∀x∈sphere ξ (δ*Real.exp T),v x=0)
    (hsw : ∀x∈closedBall ξ (δ*Real.exp T),|w x|≤radius)
    (hsv : ∀x∈closedBall ξ (δ*Real.exp T),|v x|≤radius)
    (hmw₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hmw₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hmv₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*v x)=0)
    (hmv₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*v x)=0)
    (hPw : SmoothNonlinearWeakEquation.WeakEquation δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x))
    (hPv : SmoothNonlinearWeakEquation.WeakEquation δ ξ T v
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ d₀ d₁ d₂ x)) :
    c₀=d₀ ∧ c₁=d₁ ∧ c₂=d₂ ∧ ∀x∈closedBall ξ (δ*Real.exp T),w x=v x := by
  have hS := PDELibNextR21.FullWeakData.source_continuousOn D hδ ξ S hball hr
  have hF := hS.add (augmentation_continuous hδ ξ c₀ c₁ c₂).continuousOn
  have hG := hS.add (augmentation_continuous hδ ξ d₀ d₁ d₂).continuousOn
  exact NonlinearWeakEstimates.same_source D hδ ξ S hball hr hT hw hv htw htv hsw hsv
    hmw₀ hmw₁ hmv₀ hmv₁
    ((SmoothNonlinearWeakEquation.iff_c2 hδ ξ hw hF).mp hPw)
    ((SmoothNonlinearWeakEquation.iff_c2 hδ ξ hv hG).mp hPv)

/-- A small original weighted source has a genuine physical nonlinear weak
solution. It is unique, together with its three coefficients, among all
continuous-on-disk weak candidates with the true trace, moments and radius
bound. The competing field need not be continuous outside the closed disk. -/
theorem exists_unique_solution (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S : Space D) (hsmall : inverseConstant*‖S‖≤radius/2) :
    ∃ (w : ℂ → ℝ) (c₀ c₁ c₂ : ℝ), Continuous w ∧
      (∀x∈sphere ξ (δ*Real.exp T),w x=0) ∧
      (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0 ∧
      (∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0) ∧
      (∀x∈closedBall ξ (δ*Real.exp T),|w x|≤radius ∧ |w x|≤2*inverseConstant*‖S‖) ∧
      SmoothNonlinearWeakEquation.WeakEquation δ ξ T w
        (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x) ∧
      ∀ (v : ℂ → ℝ) (d₀ d₁ d₂ : ℝ),
        ContinuousOn v (closedBall ξ (δ*Real.exp T)) →
        (∀x∈sphere ξ (δ*Real.exp T),v x=0) →
        (∀x∈closedBall ξ (δ*Real.exp T),|v x|≤radius) →
        (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*v x)=0 →
        (∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*v x)=0) →
        SmoothNonlinearWeakEquation.WeakEquation δ ξ T v
          (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ d₀ d₁ d₂ x) →
        d₀=c₀ ∧ d₁=c₁ ∧ d₂=c₂ ∧ ∀x∈closedBall ξ (δ*Real.exp T),v x=w x := by
  obtain ⟨w,c₀,c₁,c₂,hw,htw,hmw₀,hmw₁,hsw,hPw⟩ :=
    NonlinearWeakExistence.exists_solution D hδ ξ hball hr hT S hsmall
  have hsmallw : ∀x∈closedBall ξ (δ*Real.exp T),|w x|≤radius ∧
      |w x|≤2*inverseConstant*‖S‖ := by simpa only [Real.norm_eq_abs] using hsw
  have hPs : SmoothNonlinearWeakEquation.WeakEquation δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x) := by
    intro φ hφ hc hs
    exact hPw φ (hφ.of_le (by simp)) hc hs
  refine ⟨w,c₀,c₁,c₂,hw,htw,hmw₀,hmw₁,hsmallw,hPs,?_⟩
  intro v d₀ d₁ d₂ hv htv hsv hmv₀ hmv₁ hPv
  exact same_source D hδ ξ S hball hr hT hv hw.continuousOn htv htw hsv
    (fun x hx => (hsmallw x hx).1) hmv₀ hmv₁ hmw₀ hmw₁ hPv hPs

/-- If the actual linear solver responds nontrivially to the original source,
the unique small nonlinear weak solution has a genuine nonzero point inside
the physical closed disk. -/
theorem exists_unique_nonzero_solution (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S : Space D) (hsmall : inverseConstant*‖S‖≤radius/2)
    (hresponse : operator D hδ ξ hball hr hT S≠0) :
    ∃ (w : ℂ → ℝ) (c₀ c₁ c₂ : ℝ), Continuous w ∧
      (∀x∈sphere ξ (δ*Real.exp T),w x=0) ∧
      (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0 ∧
      (∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0) ∧
      (∀x∈closedBall ξ (δ*Real.exp T),|w x|≤radius ∧ |w x|≤2*inverseConstant*‖S‖) ∧
      SmoothNonlinearWeakEquation.WeakEquation δ ξ T w
        (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x) ∧
      (∃x∈closedBall ξ (δ*Real.exp T),w x≠0) ∧
      ∀ (v : ℂ → ℝ) (d₀ d₁ d₂ : ℝ),
        ContinuousOn v (closedBall ξ (δ*Real.exp T)) →
        (∀x∈sphere ξ (δ*Real.exp T),v x=0) →
        (∀x∈closedBall ξ (δ*Real.exp T),|v x|≤radius) →
        (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*v x)=0 →
        (∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*v x)=0) →
        SmoothNonlinearWeakEquation.WeakEquation δ ξ T v
          (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ d₀ d₁ d₂ x) →
        d₀=c₀ ∧ d₁=c₁ ∧ d₂=c₂ ∧ ∀x∈closedBall ξ (δ*Real.exp T),v x=w x := by
  obtain ⟨w,c₀,c₁,c₂,hw,htw,hmw₀,hmw₁,hsw,hPw,hn⟩ :=
    NonlinearWeakExistence.exists_nonzero_solution D hδ ξ hball hr hT S hsmall hresponse
  have hsmallw : ∀x∈closedBall ξ (δ*Real.exp T),|w x|≤radius ∧
      |w x|≤2*inverseConstant*‖S‖ := by simpa only [Real.norm_eq_abs] using hsw
  have hPs : SmoothNonlinearWeakEquation.WeakEquation δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x) := by
    intro φ hφ hc hs
    exact hPw φ (hφ.of_le (by simp)) hc hs
  refine ⟨w,c₀,c₁,c₂,hw,htw,hmw₀,hmw₁,hsmallw,hPs,hn,?_⟩
  intro v d₀ d₁ d₂ hv htv hsv hmv₀ hmv₁ hPv
  exact same_source D hδ ξ S hball hr hT hv hw.continuousOn htv htw hsv
    (fun x hx => (hsmallw x hx).1) hmv₀ hmv₁ hmw₀ hmw₁ hPv hPs

end PDELibNextR22.NonlinearWeakWellPosed
