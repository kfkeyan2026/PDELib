import PDELibNextR22.Bubble.NonlinearWeakIdentification
import PDELibNextR18.Bubble.NonlinearEstimates

/-!
# Uniform estimates for arbitrary actual nonlinear weak disk candidates

Original private PDELib R22 proofs, 2026, by OpenAI Codex /root.
The inputs are physical continuous weak PDE candidates with actual trace,
area moments and pointwise smallness. Their actual encoded fixed points are
proved by R22 identification; no inverse or fixed-point hypothesis occurs.
The accepted R18 contraction estimates then give physical source stability,
uniqueness of all three multipliers and a quadratic linear-response error.
The disk geometry and whole-bubble potential remain explicit. Retain all
inherited authorship, dependency notices and personal research-use scope.
-/
noncomputable section
open Real Set Metric MeasureTheory
namespace PDELibNextR22.NonlinearWeakEstimates
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 LocalFourierSource
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16 FullLinear
open PDELibNextR18
open PDELibNextR20.AugmentedSourceFourier
open NonlinearCorrection
open WeakCandidate

/-- Uniform norm estimate for the actual coordinate of any small weak solution. -/
theorem coordinate_bound (D : Domain) {δ r T c₀ c₁ c₂ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r⊆D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), w x=0)
    (hsmall : ∀x∈closedBall ξ (δ*Real.exp T), |w x|≤radius)
    (hm₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hm₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hPDE : NonlinearWeakEquation.WeakEquation δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x)) :
    ‖coordinate D δ T ξ hw htrace‖≤2*inverseConstant*‖S‖ := by
  have hc := coordinate_radius D δ T ξ hw htrace hsmall
  have H := (NonlinearWeakIdentification.identify D hδ ξ S hball hr hT hw htrace
    (hc.trans radius_le_one) hm₀ hm₁ hPDE).1
  exact NonlinearEstimates.correction_bound D hδ ξ hball hr hT S _ hc H

/-- The uniform physical estimate requires no representation premise. -/
theorem pointwise_bound (D : Domain) {δ r T c₀ c₁ c₂ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r⊆D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), w x=0)
    (hsmall : ∀x∈closedBall ξ (δ*Real.exp T), |w x|≤radius)
    (hm₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hm₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hPDE : NonlinearWeakEquation.WeakEquation δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x)) :
    ∀x∈closedBall ξ (δ*Real.exp T), |w x|≤2*inverseConstant*‖S‖ := by
  intro x hx
  have hxD : x∈D.region := hball ((closedBall_subset_closedBall hr) hx)
  have H := coordinate_bound D hδ ξ S hball hr hT hw htrace hsmall hm₀ hm₁ hPDE
  have e := coordinate_on D δ T ξ hw htrace ⟨x,hxD⟩ hx
  rw [←Real.norm_eq_abs,←e]
  exact ((coordinate D δ T ξ hw htrace).norm_coe_le_norm ⟨x,hxD⟩).trans H

/-- Quadratic error against the actual constructed linear coordinate. -/
theorem linear_error (D : Domain) {δ r T c₀ c₁ c₂ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r⊆D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), w x=0)
    (hsmall : ∀x∈closedBall ξ (δ*Real.exp T), |w x|≤radius)
    (hm₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hm₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hPDE : NonlinearWeakEquation.WeakEquation δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x)) :
    ‖coordinate D δ T ξ hw htrace-operator D hδ ξ hball hr hT S‖≤
      32*inverseConstant^3*Real.exp 1*‖S‖^2 := by
  have hc := coordinate_radius D δ T ξ hw htrace hsmall
  have H := (NonlinearWeakIdentification.identify D hδ ξ S hball hr hT hw htrace
    (hc.trans radius_le_one) hm₀ hm₁ hPDE).1
  exact NonlinearEstimates.linear_error_source D hδ ξ hball hr hT S _ hc H

/-- Lipschitz stability between arbitrary weak candidates for two original sources. -/
theorem coordinate_stability (D : Domain) {δ r T c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S Q : WeightedSource.Space D) (hball : closedBall ξ r⊆D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) {w v : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (hv : ContinuousOn v (closedBall ξ (δ*Real.exp T)))
    (htw : ∀x∈sphere ξ (δ*Real.exp T), w x=0)
    (htv : ∀x∈sphere ξ (δ*Real.exp T), v x=0)
    (hsw : ∀x∈closedBall ξ (δ*Real.exp T), |w x|≤radius)
    (hsv : ∀x∈closedBall ξ (δ*Real.exp T), |v x|≤radius)
    (hmw₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hmw₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hmv₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*v x)=0)
    (hmv₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*v x)=0)
    (hPw : NonlinearWeakEquation.WeakEquation δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x))
    (hPv : NonlinearWeakEquation.WeakEquation δ ξ T v
      (fun x => physicalData D (δ^2) ξ Q x+augmentation δ ξ d₀ d₁ d₂ x)) :
    ‖coordinate D δ T ξ hw htw-coordinate D δ T ξ hv htv‖≤
      2*inverseConstant*‖S-Q‖ := by
  have hcw := coordinate_radius D δ T ξ hw htw hsw
  have hcv := coordinate_radius D δ T ξ hv htv hsv
  have Hw := (NonlinearWeakIdentification.identify D hδ ξ S hball hr hT hw htw
    (hcw.trans radius_le_one) hmw₀ hmw₁ hPw).1
  have Hv := (NonlinearWeakIdentification.identify D hδ ξ Q hball hr hT hv htv
    (hcv.trans radius_le_one) hmv₀ hmv₁ hPv).1
  exact NonlinearEstimates.source_stability D hδ ξ hball hr hT S Q _ _ hcw hcv Hw Hv

/-- The quantitative source estimate holds pointwise on the entire physical closed disk. -/
theorem pointwise_stability (D : Domain) {δ r T c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S Q : WeightedSource.Space D) (hball : closedBall ξ r⊆D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) {w v : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (hv : ContinuousOn v (closedBall ξ (δ*Real.exp T)))
    (htw : ∀x∈sphere ξ (δ*Real.exp T), w x=0)
    (htv : ∀x∈sphere ξ (δ*Real.exp T), v x=0)
    (hsw : ∀x∈closedBall ξ (δ*Real.exp T), |w x|≤radius)
    (hsv : ∀x∈closedBall ξ (δ*Real.exp T), |v x|≤radius)
    (hmw₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hmw₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hmv₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*v x)=0)
    (hmv₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*v x)=0)
    (hPw : NonlinearWeakEquation.WeakEquation δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x))
    (hPv : NonlinearWeakEquation.WeakEquation δ ξ T v
      (fun x => physicalData D (δ^2) ξ Q x+augmentation δ ξ d₀ d₁ d₂ x)) :
    ∀x∈closedBall ξ (δ*Real.exp T), |w x-v x|≤2*inverseConstant*‖S-Q‖ := by
  intro x hx
  have hxD : x∈D.region := hball ((closedBall_subset_closedBall hr) hx)
  have H := coordinate_stability D hδ ξ S Q hball hr hT hw hv htw htv hsw hsv
    hmw₀ hmw₁ hmv₀ hmv₁ hPw hPv
  have e : (coordinate D δ T ξ hw htw-coordinate D δ T ξ hv htv) ⟨x,hxD⟩=w x-v x := by
    change coordinate D δ T ξ hw htw ⟨x,hxD⟩-coordinate D δ T ξ hv htv ⟨x,hxD⟩=w x-v x
    rw [coordinate_on D δ T ξ hw htw ⟨x,hxD⟩ hx,
      coordinate_on D δ T ξ hv htv ⟨x,hxD⟩ hx]
  rw [←Real.norm_eq_abs,←e]
  exact ((coordinate D δ T ξ hw htw-coordinate D δ T ξ hv htv).norm_coe_le_norm
    ⟨x,hxD⟩).trans H

/-- The original nonlinear weak source determines the physical field and all
three actual augmentation multipliers among candidates in the small ball. -/
theorem same_source (D : Domain) {δ r T c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r⊆D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) {w v : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (hv : ContinuousOn v (closedBall ξ (δ*Real.exp T)))
    (htw : ∀x∈sphere ξ (δ*Real.exp T), w x=0)
    (htv : ∀x∈sphere ξ (δ*Real.exp T), v x=0)
    (hsw : ∀x∈closedBall ξ (δ*Real.exp T), |w x|≤radius)
    (hsv : ∀x∈closedBall ξ (δ*Real.exp T), |v x|≤radius)
    (hmw₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hmw₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hmv₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*v x)=0)
    (hmv₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*v x)=0)
    (hPw : NonlinearWeakEquation.WeakEquation δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x))
    (hPv : NonlinearWeakEquation.WeakEquation δ ξ T v
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ d₀ d₁ d₂ x)) :
    c₀=d₀ ∧ c₁=d₁ ∧ c₂=d₂ ∧ ∀x∈closedBall ξ (δ*Real.exp T), w x=v x := by
  have hcw := coordinate_radius D δ T ξ hw htw hsw
  have hcv := coordinate_radius D δ T ξ hv htv hsv
  have Hw := NonlinearWeakIdentification.identify D hδ ξ S hball hr hT hw htw
    (hcw.trans radius_le_one) hmw₀ hmw₁ hPw
  have Hv := NonlinearWeakIdentification.identify D hδ ξ S hball hr hT hv htv
    (hcv.trans radius_le_one) hmv₀ hmv₁ hPv
  have H := coordinate_stability D hδ ξ S S hball hr hT hw hv htw htv hsw hsv
    hmw₀ hmw₁ hmv₀ hmv₁ hPw hPv
  have heq : coordinate D δ T ξ hw htw=coordinate D δ T ξ hv htv := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa only [sub_self,norm_zero,mul_zero] using H) (norm_nonneg _)
  have hsource : source D hδ ξ S (coordinate D δ T ξ hw htw) (hcw.trans radius_le_one)=
      source D hδ ξ S (coordinate D δ T ξ hv htv) (hcv.trans radius_le_one) := by
    simp only [heq]
  refine ⟨?_,?_,?_,?_⟩
  · exact Hw.2.1.trans ((congrArg (fun A => PDELibNextR13.ScaleDomain.multiplier
      D hδ ξ A hball T) hsource).trans Hv.2.1.symm)
  · exact Hw.2.2.1.trans ((congrArg (fun A => PDELibNextR11.TranslationDomain.multiplier
      D hδ ξ A hball T Real.cos) hsource).trans Hv.2.2.1.symm)
  · exact Hw.2.2.2.1.trans ((congrArg (fun A => PDELibNextR11.TranslationDomain.multiplier
      D hδ ξ A hball T Real.sin) hsource).trans Hv.2.2.2.1.symm)
  · intro x hx
    have hxD : x∈D.region := hball ((closedBall_subset_closedBall hr) hx)
    calc
      w x = coordinate D δ T ξ hw htw ⟨x,hxD⟩ :=
        (coordinate_on D δ T ξ hw htw ⟨x,hxD⟩ hx).symm
      _ = coordinate D δ T ξ hv htv ⟨x,hxD⟩ := congrArg (fun A => A ⟨x,hxD⟩) heq
      _ = v x := coordinate_on D δ T ξ hv htv ⟨x,hxD⟩ hx

/-- The quadratic error is against the actual physical full-mode linear field,
not merely a coordinate expression. -/
theorem pointwise_linear_error (D : Domain) {δ r T c₀ c₁ c₂ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : closedBall ξ r⊆D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), w x=0)
    (hsmall : ∀x∈closedBall ξ (δ*Real.exp T), |w x|≤radius)
    (hm₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hm₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hPDE : NonlinearWeakEquation.WeakEquation δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x)) :
    ∀x∈closedBall ξ (δ*Real.exp T),
      |w x-fullField D hδ ξ T S hball x|≤32*inverseConstant^3*Real.exp 1*‖S‖^2 := by
  intro x hx
  have hxD : x∈D.region := hball ((closedBall_subset_closedBall hr) hx)
  have H := linear_error D hδ ξ S hball hr hT hw htrace hsmall hm₀ hm₁ hPDE
  have eL : operator D hδ ξ hball hr hT S ⟨x,hxD⟩=fullField D hδ ξ T S hball x := by
    change ZeroExtension.operator D δ T ξ
      (PDELibNextR17.ComplementSolver.dirichletOperator D hδ ξ hball hr hT S) ⟨x,hxD⟩=_
    exact ZeroExtension.operator_apply_on D δ T ξ _ ⟨x,hxD⟩ hx
  have e : (coordinate D δ T ξ hw htrace-operator D hδ ξ hball hr hT S) ⟨x,hxD⟩=
      w x-fullField D hδ ξ T S hball x := by
    change coordinate D δ T ξ hw htrace ⟨x,hxD⟩-operator D hδ ξ hball hr hT S ⟨x,hxD⟩=_
    rw [coordinate_on D δ T ξ hw htrace ⟨x,hxD⟩ hx,eL]
  rw [←Real.norm_eq_abs,←e]
  exact ((coordinate D δ T ξ hw htrace-operator D hδ ξ hball hr hT S).norm_coe_le_norm
    ⟨x,hxD⟩).trans H

end PDELibNextR22.NonlinearWeakEstimates
