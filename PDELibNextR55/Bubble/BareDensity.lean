import PDELibNextR54.Bubble.ReducedRemainder

/-!
# Exact projected-defect density and supported integral identities

Original private PDELib R55 proofs by OpenAI Codex /root.
The ambient expression is identified with the actual closure-space PDE defect.
Its algebra is used only under the original supported Jacobi tests; the chosen
Tietze extension is never assumed globally linear. Preserve all inherited
PDELib, Mathlib and DifferentialGeometry author and license notices.
Personal research only; no publication or external transmission.
-/
noncomputable section
open Set Metric MeasureTheory
namespace PDELibNextR55.BareDensity
open PDELibNextR7.MovingProjection
open PDELibNextR28.EnergyJacobi (coefficient)
open PDELibNextR36
open PDELibNextR38.DetunedData
open PDELibNextR25.DomainContinuousExtension (extend extend_apply)
open PDELibNextR54.MixedSourcePairing

/-- Ambient formula for the actual coefficient defect, without proof arguments. -/
def density (D : Domain) (δ : ℝ) (ξ : ℂ) (σ : ℝ) (z : ℂ) : ℝ :=
  coefficient δ ξ z *
    (1-Real.exp (σ+regularLift D ξ z-regularLift D ξ ξ+error D (δ^2) ξ z))

/-- The formula is the actual original PDE defect at every closure point. -/
theorem defectMap_eq_density (D : Domain) {δ d : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (σ : ℝ)
    (x : closure D.region) : defectMap D hδ hd hsep σ x=density D δ ξ σ x := by
  rw [defectMap_apply,PDELibNextR28.BubblePotentialParameters.potential_apply D hδ,
    projected_density (sq_pos_of_pos hδ)]
  simp only [density,coefficient,load,matchingLoad,sqDist]
  rw [show σ+regularLift D ξ x-regularLift D ξ ξ+error D (δ^2) ξ x=
    σ+(-regularLift D ξ ξ)+(regularLift D ξ x+error D (δ^2) ξ x) by ring]
  simp only [Real.exp_add]
  ring

/-- Exact split isolates load detuning without assuming a limit of σ/δ. -/
theorem density_decompose (D : Domain) (δ : ℝ) (ξ : ℂ) (σ : ℝ) (z : ℂ) :
    density D δ ξ σ z=Real.exp σ*density D δ ξ 0 z+
      (1-Real.exp σ)*coefficient δ ξ z := by
  unfold density
  rw [show σ+regularLift D ξ z-regularLift D ξ ξ+error D (δ^2) ξ z=
    σ+(0+regularLift D ξ z-regularLift D ξ ξ+error D (δ^2) ξ z) by ring,
    Real.exp_add]
  ring

/-- Actual extension and explicit density agree after supported multiplication. -/
theorem supported_density (D : Domain) {δ d T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (hT : 0<T)
    (hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆D.region)
    (σ : ℝ) (i : Fin 3) (z : ℂ) :
    extend D (defectMap D hδ hd hsep σ) z*MixedGram.test δ T ξ i z=
      density D δ ξ σ z*MixedGram.test δ T ξ i z := by
  by_cases hz : MixedGram.test δ T ξ i z=0
  · simp only [hz,mul_zero]
  · have hzD : z∈closure D.region := subset_closure
      (hwide (MixedGram.test_tsupport hδ hT ξ i (subset_tsupport _ hz)))
    have h := extend_apply D (defectMap D hδ hd hsep σ) ⟨z,hzD⟩
    change extend D (defectMap D hδ hd hsep σ) z=_ at h
    rw [h,defectMap_eq_density D hδ hd hsep]

/-- These actual ambient integrands are integrable, by supported identification. -/
theorem density_test_integrable (D : Domain) {δ d T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (hT : 0<T)
    (hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆D.region)
    (σ : ℝ) (i : Fin 3) :
    Integrable (fun z=>density D δ ξ σ z*MixedGram.test δ T ξ i z) := by
  have h:=pairing_integrable D hδ hT ξ i (defectMap D hδ hd hsep σ)
  simpa only [supported_density D hδ hd hsep hT hwide σ i] using h

/-- Genuine PDE source pairing equals the explicit density integral. -/
theorem pairing_eq_integral (D : Domain) {δ d T : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (hT : 0<T)
    (hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆D.region)
    (σ : ℝ) (i : Fin 3) :
    pairing D δ T ξ i (defectMap D hδ hd hsep σ)=
      ∫z,density D δ ξ σ z*MixedGram.test δ T ξ i z := by
  unfold pairing
  simp_rw [supported_density D hδ hd hsep hT hwide σ i]

/-- The weighted norm gives a true integrable blow-up majorant, only where
needed by the original supported test. It does not bound an arbitrary extension. -/
theorem scaled_density_test_bound (D : Domain) {δ d T q : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hsep : Separated D d ξ) (hT : 0<T)
    (hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆D.region)
    (hq : 0≤q) (σ : ℝ)
    (hE : SourceNorm.sourceNorm D hδ ξ (defectMap D hδ hd hsep σ)≤q*δ)
    (i : Fin 3) (y : ℂ) :
    |δ*density D δ ξ σ (ξ+δ • y)*MixedGram.test δ T ξ i (ξ+δ • y)|≤
      q*SourceNormDual.profile y := by
  by_cases ht : MixedGram.test δ T ξ i (ξ+δ • y)=0
  · simp only [ht,mul_zero,abs_zero]
    exact mul_nonneg hq (SourceNormDual.profile_pos y).le
  · have hzD : ξ+δ • y∈closure D.region := subset_closure
      (hwide (MixedGram.test_tsupport hδ hT ξ i (subset_tsupport _ ht)))
    have h:= (SourceNorm.weighted_pointwise D hδ ξ
      (defectMap D hδ hd hsep σ) ⟨ξ+δ • y,hzD⟩).trans hE
    rw [defectMap_eq_density D hδ hd hsep] at h
    have hw:=PDELibNextR35.SourceWeightBlowup.weight_affine hδ ξ y
    change sourceWeight (δ^2) ξ (ξ+δ • y)=_ at hw
    rw [hw] at h
    have hv : 0<(Real.sqrt (1+‖y‖^2))^3 := by positivity
    have hb : δ*|density D δ ξ σ (ξ+δ • y)|≤q/(Real.sqrt (1+‖y‖^2))^3 := by
      apply (le_div_iff₀ hv).mpr
      have H : δ*((δ*|density D δ ξ σ (ξ+δ • y)|)*(Real.sqrt (1+‖y‖^2))^3)≤δ*q := by
        nlinarith [h]
      exact (mul_le_mul_iff_right₀ hδ).mp H
    rw [abs_mul,abs_mul,abs_of_pos hδ]
    calc
      _ ≤ (δ*|density D δ ξ σ (ξ+δ • y)|)*1 :=
        mul_le_mul_of_nonneg_left (MixedTests.test_abs_le hδ T ξ i _) (by positivity)
      _ ≤ q*SourceNormDual.profile y := by simpa only [mul_one,div_eq_mul_inv,SourceNormDual.profile] using hb

end PDELibNextR55.BareDensity
