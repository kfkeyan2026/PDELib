import PDELibNextR24.Bubble.ProjectedNonlinearWeakCandidate
import PDELibNextR24.Bubble.ProjectedNonlinearWeakExistence
import PDELibNextR24.Bubble.ProjectedNonlinearEstimates

/-!
# Actual physical weak well-posedness for the projected-potential correction

Original private PDELib R24 proofs by OpenAI Codex /weak_r24, using the
actual R24 inverse/contraction implementation of /nonlinear_r24 and physical
existence construction of /root. Arbitrary candidates are specified by their
true smooth-test nonlinear PDE, closed-disk continuity, zero trace, three
area moments and explicit physical smallness. Fixed-point identities and
three multiplier values are conclusions, not hypotheses. Equality is on the
physical closed disk only, leaving arbitrary exterior extensions unrestricted.
This is an augmented contained-disk problem, not full-domain Robin closure.
Preserve inherited authorship and personal research-use restrictions.
-/
noncomputable section
open Real Set Metric MeasureTheory
namespace PDELibNextR24.ProjectedNonlinearWeakWellPosed
open PDELibNextR7.MovingProjection
open PDELibNextR8 WeightedSource LocalFourierSource
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16 FullLinear
open PDELibNextR20.AugmentedSourceFourier
open PDELibNextR22.WeakCandidate
open PDELibNextR23
open ProjectedNonlinearCorrection

/-- The original source determines both the physical field and all three
augmentation coefficients among all small genuine weak candidates. -/
theorem same_source {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) {c₀ c₁ c₂ d₀ d₁ d₂ : ℝ}
    (S : Space D) {w v : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (hv : ContinuousOn v (closedBall ξ (δ*Real.exp T)))
    (htw : ∀x∈sphere ξ (δ*Real.exp T),w x=0)
    (htv : ∀x∈sphere ξ (δ*Real.exp T),v x=0)
    (hsw : ∀x∈closedBall ξ (δ*Real.exp T),|w x|≤radius δ d R r)
    (hsv : ∀x∈closedBall ξ (δ*Real.exp T),|v x|≤radius δ d R r)
    (hmw₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hmw₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hmv₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*v x)=0)
    (hmv₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*v x)=0)
    (hPw : ProjectedNonlinearWeakEquation.WeakEquation D δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x))
    (hPv : ProjectedNonlinearWeakEquation.WeakEquation D δ ξ T v
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ d₀ d₁ d₂ x)) :
    c₀=d₀ ∧ c₁=d₁ ∧ c₂=d₂ ∧ ∀x∈closedBall ξ (δ*Real.exp T),w x=v x := by
  have hu := ProjectedNonlinearWeakCandidate.coordinate_radius (D:=D) hδ hd hr hw htw hsw
  have hv' := ProjectedNonlinearWeakCandidate.coordinate_radius (D:=D) hδ hd hr hv htv hsv
  have hu₁ := hu.trans (radius_le_one (R:=R) hδ hd hr)
  have hv₁ := hv'.trans (radius_le_one (R:=R) hδ hd hr)
  have H := ProjectedNonlinearWeakCandidate.identify hδ hδ1 hd hr hsep houter hball hrT hT hgeom
    S hw htw hu₁ hmw₀ hmw₁ hPw
  have K := ProjectedNonlinearWeakCandidate.identify hδ hδ1 hd hr hsep houter hball hrT hT hgeom
    S hv htv hv₁ hmv₀ hmv₁ hPv
  have E := ProjectedNonlinearEstimates.same_source hδ hδ1 hd hr hsep houter hball hrT hT hgeom
    S (coordinate D δ T ξ hw htw) (coordinate D δ T ξ hv htv) hu hv' H.1 K.1
  have eQ : source hδ hδ1 hd hr hsep houter hball S (coordinate D δ T ξ hw htw) hu₁=
      source hδ hδ1 hd hr hsep houter hball S (coordinate D δ T ξ hv htv) hv₁ := by
    ext x
    simp only [source_apply]
    rw [show (coordinate D δ T ξ hw htw) x=(coordinate D δ T ξ hv htv) x from congrArg (fun f : Space D => f x) E]
  have H₀ := H.2.1
  have H₁ := H.2.2.1
  have H₂ := H.2.2.2.1
  rw [eQ] at H₀ H₁ H₂
  refine ⟨H₀.trans K.2.1.symm,H₁.trans K.2.2.1.symm,H₂.trans K.2.2.2.1.symm,?_⟩
  intro x hx
  have hxD := hball ((closedBall_subset_closedBall hrT) hx)
  have e := congrArg (fun f : Space D => f ⟨x,hxD⟩) E
  simpa only [coordinate_on D δ T ξ hw htw ⟨x,hxD⟩ hx,
    coordinate_on D δ T ξ hv htv ⟨x,hxD⟩ hx] using e

/-- Uniform stability for arbitrary physical weak candidates with different
original sources; no separate source-size condition is needed here. -/
theorem pointwise_stability {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2) {c₀ c₁ c₂ d₀ d₁ d₂ : ℝ}
    (S Q : Space D) {w v : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (hv : ContinuousOn v (closedBall ξ (δ*Real.exp T)))
    (htw : ∀x∈sphere ξ (δ*Real.exp T),w x=0)
    (htv : ∀x∈sphere ξ (δ*Real.exp T),v x=0)
    (hsw : ∀x∈closedBall ξ (δ*Real.exp T),|w x|≤radius δ d R r)
    (hsv : ∀x∈closedBall ξ (δ*Real.exp T),|v x|≤radius δ d R r)
    (hmw₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0)
    (hmw₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0)
    (hmv₀ : (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*v x)=0)
    (hmv₁ : ∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*v x)=0)
    (hPw : ProjectedNonlinearWeakEquation.WeakEquation D δ ξ T w
      (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x))
    (hPv : ProjectedNonlinearWeakEquation.WeakEquation D δ ξ T v
      (fun x => physicalData D (δ^2) ξ Q x+augmentation δ ξ d₀ d₁ d₂ x)) :
    ∀x∈closedBall ξ (δ*Real.exp T),|w x-v x|≤4*inverseConstant*‖S-Q‖ := by
  have hu := ProjectedNonlinearWeakCandidate.coordinate_radius (D:=D) hδ hd hr hw htw hsw
  have hv' := ProjectedNonlinearWeakCandidate.coordinate_radius (D:=D) hδ hd hr hv htv hsv
  have hu₁ := hu.trans (radius_le_one (R:=R) hδ hd hr)
  have hv₁ := hv'.trans (radius_le_one (R:=R) hδ hd hr)
  have H := ProjectedNonlinearWeakCandidate.fixedpoint hδ hδ1 hd hr hsep houter hball hrT hT hgeom
    S hw htw hu₁ hmw₀ hmw₁ hPw
  have K := ProjectedNonlinearWeakCandidate.fixedpoint hδ hδ1 hd hr hsep houter hball hrT hT hgeom
    Q hv htv hv₁ hmv₀ hmv₁ hPv
  have B := ProjectedNonlinearEstimates.source_stability hδ hδ1 hd hr hsep houter hball hrT hT hgeom
    S Q (coordinate D δ T ξ hw htw) (coordinate D δ T ξ hv htv) hu hv' H K
  intro x hx
  have hxD := hball ((closedBall_subset_closedBall hrT) hx)
  have e : ((coordinate D δ T ξ hw htw)-(coordinate D δ T ξ hv htv)) ⟨x,hxD⟩=w x-v x := by
    change (coordinate D δ T ξ hw htw) ⟨x,hxD⟩-(coordinate D δ T ξ hv htv) ⟨x,hxD⟩=_
    rw [coordinate_on D δ T ξ hw htw ⟨x,hxD⟩ hx,
      coordinate_on D δ T ξ hv htv ⟨x,hxD⟩ hx]
  rw [←Real.norm_eq_abs,←e]
  exact (((coordinate D δ T ξ hw htw)-(coordinate D δ T ξ hv htv)).norm_coe_le_norm _).trans B

/-- A genuinely small original source produces a unique physical correction
and uniquely determined three multipliers in the explicit small candidate class. -/
theorem exists_unique_solution {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hδ1 : δ^2≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region, ‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hrT : δ*Real.exp T≤r) (hT : threshold≤T)
    (hgeom : inverseConstant*residualConstant d R r*δ≤1/2)
    (S : Space D) (hsource : 2*inverseConstant*‖S‖≤radius δ d R r/2) :
    ∃ (w : ℂ → ℝ) (c₀ c₁ c₂ : ℝ),
      ContinuousOn w (closedBall ξ (δ*Real.exp T)) ∧
      (∀x∈sphere ξ (δ*Real.exp T),w x=0) ∧
      (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*w x)=0 ∧
      (∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0) ∧
      (∀x∈closedBall ξ (δ*Real.exp T),‖w x‖≤radius δ d R r ∧ ‖w x‖≤4*inverseConstant*‖S‖) ∧
      ProjectedNonlinearWeakEquation.WeakEquation D δ ξ T w
        (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x) ∧
      ∀ (v : ℂ → ℝ) (d₀ d₁ d₂ : ℝ),
        ContinuousOn v (closedBall ξ (δ*Real.exp T)) →
        (∀x∈sphere ξ (δ*Real.exp T),v x=0) →
        (∀x∈closedBall ξ (δ*Real.exp T),|v x|≤radius δ d R r) →
        (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*v x)=0 →
        (∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*v x)=0) →
        ProjectedNonlinearWeakEquation.WeakEquation D δ ξ T v
          (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ d₀ d₁ d₂ x) →
        d₀=c₀ ∧ d₁=c₁ ∧ d₂=c₂ ∧ ∀x∈closedBall ξ (δ*Real.exp T),v x=w x := by
  obtain ⟨w,c₀,c₁,c₂,hw,htw,hmw₀,hmw₁,hsw,hPw⟩ :=
    ProjectedNonlinearWeakExistence.exists_solution hδ hδ1 hd hr hsep houter hball hrT hT hgeom S hsource
  refine ⟨w,c₀,c₁,c₂,hw,htw,hmw₀,hmw₁,hsw,hPw,?_⟩
  intro v d₀ d₁ d₂ hv htv hsv hmv₀ hmv₁ hPv
  exact same_source hδ hδ1 hd hr hsep houter hball hrT hT hgeom S hv hw htv htw hsv
    (fun x hx => by simpa only [Real.norm_eq_abs] using (hsw x hx).1)
    hmv₀ hmv₁ hmw₀ hmw₁ hPv hPw

/-- A genuinely small original source produces a unique physical correction
and uniquely determined three multipliers in the explicit small candidate class. -/
theorem exists_unique_nonzero_solution {D : Domain} {δ d R r T : ℝ} {ξ : ℂ}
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
      (∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*w x)=0) ∧
      (∀x∈closedBall ξ (δ*Real.exp T),‖w x‖≤radius δ d R r ∧ ‖w x‖≤4*inverseConstant*‖S‖) ∧
      ProjectedNonlinearWeakEquation.WeakEquation D δ ξ T w
        (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ c₀ c₁ c₂ x) ∧
      (∃x∈closedBall ξ (δ*Real.exp T),w x≠0) ∧
      ∀ (v : ℂ → ℝ) (d₀ d₁ d₂ : ℝ),
        ContinuousOn v (closedBall ξ (δ*Real.exp T)) →
        (∀x∈sphere ξ (δ*Real.exp T),v x=0) →
        (∀x∈closedBall ξ (δ*Real.exp T),|v x|≤radius δ d R r) →
        (∫x : ℂ,ScaleWeakData.correctionSource δ ξ x*v x)=0 →
        (∀b : Bool,(∫x : ℂ,TranslationWeakProfile.corrector b δ ξ x*v x)=0) →
        ProjectedNonlinearWeakEquation.WeakEquation D δ ξ T v
          (fun x => physicalData D (δ^2) ξ S x+augmentation δ ξ d₀ d₁ d₂ x) →
        d₀=c₀ ∧ d₁=c₁ ∧ d₂=c₂ ∧ ∀x∈closedBall ξ (δ*Real.exp T),v x=w x := by
  obtain ⟨w,c₀,c₁,c₂,hw,htw,hmw₀,hmw₁,hsw,hPw,hn⟩ :=
    ProjectedNonlinearWeakExistence.exists_nonzero_solution hδ hδ1 hd hr hsep houter hball hrT hT hgeom S hsource hresponse
  refine ⟨w,c₀,c₁,c₂,hw,htw,hmw₀,hmw₁,hsw,hPw,hn,?_⟩
  intro v d₀ d₁ d₂ hv htv hsv hmv₀ hmv₁ hPv
  exact same_source hδ hδ1 hd hr hsep houter hball hrT hT hgeom S hv hw htv htw hsv
    (fun x hx => by simpa only [Real.norm_eq_abs] using (hsw x hx).1)
    hmv₀ hmv₁ hmw₀ hmw₁ hPv hPw

end PDELibNextR24.ProjectedNonlinearWeakWellPosed
