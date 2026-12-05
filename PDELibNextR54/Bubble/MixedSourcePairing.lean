import PDELibNextR36.Bubble.SourceNormDual
import PDELibNextR36.Bubble.MixedTests

/-!
# Actual source integrals against the original wider Jacobi tests

Original private PDELib R54 proofs by OpenAI Codex (contributor mixed_r54).
The source weight and tests are exactly the accepted R36 objects. Their true
reciprocal-weight mass and amplitude bound give a width-independent pairing
estimate. The chosen Tietze extension is not assumed linear: subtraction and
negation hold only after multiplication by the genuinely supported test.
Preserve all inherited PDELib, Mathlib and DifferentialGeometry author and
license notices. Personal research only; no publication or external sending.
-/
noncomputable section
open Set Metric MeasureTheory
namespace PDELibNextR54.MixedSourcePairing
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainContinuousExtension (extend extend_apply)
open PDELibNextR36
open SourceNorm

/-- The actual original-domain source integral, with the wider original test. -/
def pairing (D : Domain) (δ T : ℝ) (ξ : ℂ) (i : Fin 3)
    (f : C(closure D.region,ℝ)) : ℝ :=
  ∫z,extend D f z*MixedGram.test δ T ξ i z

theorem pairing_integrable (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (i : Fin 3) (f : C(closure D.region,ℝ)) :
    Integrable (fun z=>extend D f z*MixedGram.test δ T ξ i z) :=
  SourceNormDual.pairing_integrable (extend D f).continuous
    (MixedGram.test_smooth hδ hT ξ i 0).continuous (MixedGram.test_compact hδ hT ξ i)

/-- Uniform in scale, centre and width, for the actual supported wider test. -/
theorem pairing_bound (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (f : C(closure D.region,ℝ))
    (hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆D.region) (i : Fin 3) :
    |pairing D δ T ξ i f|≤SourceNormDual.mass*sourceNorm D hδ ξ f := by
  apply SourceNormDual.pairing_bound hδ ξ (sourceNorm_nonneg D hδ ξ f)
    (extend D f).continuous (MixedGram.test_smooth hδ hT ξ i 0).continuous
    (MixedGram.test_compact hδ hT ξ i) (MixedTests.test_abs_le hδ T ξ i)
  intro z hz
  have hzD : z∈closure D.region := subset_closure (hwide (MixedGram.test_tsupport hδ hT ξ i hz))
  have he := extend_apply D f ⟨z,hzD⟩
  change extend D f z=f ⟨z,hzD⟩ at he
  rw [he]
  exact weighted_pointwise D hδ ξ f ⟨z,hzD⟩

/-- Supported multiplication is compatible with subtraction even though the
chosen ambient Tietze extension itself need not be a linear map. -/
theorem extend_sub_mul_test (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (f g : C(closure D.region,ℝ))
    (hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆D.region)
    (i : Fin 3) (z : ℂ) :
    extend D (f-g) z*MixedGram.test δ T ξ i z =
      extend D f z*MixedGram.test δ T ξ i z-
        extend D g z*MixedGram.test δ T ξ i z := by
  by_cases hz : MixedGram.test δ T ξ i z=0
  · simp only [hz,mul_zero,sub_self]
  · have hzD : z∈closure D.region := subset_closure
      (hwide (MixedGram.test_tsupport hδ hT ξ i (subset_tsupport _ hz)))
    have hf := extend_apply D f ⟨z,hzD⟩
    have hg := extend_apply D g ⟨z,hzD⟩
    have hfg := extend_apply D (f-g) ⟨z,hzD⟩
    change extend D f z=f ⟨z,hzD⟩ at hf
    change extend D g z=g ⟨z,hzD⟩ at hg
    change extend D (f-g) z=(f-g) ⟨z,hzD⟩ at hfg
    rw [hf,hg,hfg,ContinuousMap.sub_apply]
    ring

/-- Subtraction is valid for the genuine supported integrals. -/
theorem pairing_sub (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (f g : C(closure D.region,ℝ))
    (hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆D.region) (i : Fin 3) :
    pairing D δ T ξ i (f-g)=pairing D δ T ξ i f-pairing D δ T ξ i g := by
  unfold pairing
  simp_rw [extend_sub_mul_test D hδ hT ξ f g hwide i]
  exact integral_sub (pairing_integrable D hδ hT ξ i f) (pairing_integrable D hδ hT ξ i g)

theorem pairing_zero (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆D.region)
    (i : Fin 3) : pairing D δ T ξ i 0=0 := by
  have H := pairing_sub D hδ hT ξ (0:C(closure D.region,ℝ)) 0 hwide i
  simpa only [sub_self] using H

theorem pairing_neg (D : Domain) {δ T : ℝ} (hδ : 0<δ) (hT : 0<T)
    (ξ : ℂ) (f : C(closure D.region,ℝ))
    (hwide : closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆D.region) (i : Fin 3) :
    pairing D δ T ξ i (-f)=-pairing D δ T ξ i f := by
  have H := pairing_sub D hδ hT ξ (0:C(closure D.region,ℝ)) f hwide i
  simpa only [zero_sub,pairing_zero D hδ hT ξ hwide i] using H

end PDELibNextR54.MixedSourcePairing
