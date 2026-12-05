import PDELibNextR36.Bubble.AugmentedTestIdentity
import PDELibNextR36.Bubble.MixedInverse
import PDELibNextR36.Bubble.MixedTests
import PDELibNextR36.Bubble.LogDefectL1
import PDELibNextR36.Bubble.SourceNormDual

/-!
# Uniform coefficient control from the actual augmented Jacobi PDE

Original private PDELib R36 proofs by OpenAI Codex /root.
The physical mixed matrix, its proved fixed inverse, actual L¹ logarithmic
residual decay and original-weight source dual estimate determine the bound.
No coefficient estimate or invertibility assumption is supplied. Retain
inherited author/license notices. Personal research use only; no external use.
-/
noncomputable section
open Set MeasureTheory
namespace PDELibNextR36.MultiplierEstimate
open PDELibNextR22.SmoothWeakEquation (C2WeakOn)
open PDELibNextR28.EnergyJacobi (coefficient)
open PDELibNextR29.SmoothBubbleSource (source)
open PDELibNextR7.MovingProjection (sourceWeight)

/-- Every original multiplier coefficient is controlled by an actual residual
pairing; the constants are proved independent of domain, scale and centre. -/
theorem exists_uniform_bound :
    ∃ C : ℝ,0<C ∧ ∀ (Ω : Set ℂ) (δ T : ℝ) (hδ : 0<δ) (_hT : 0<T)
      (ξ : ℂ) (u f : ℂ → ℝ) (c : Fin 3 → ℝ) (B M : ℝ),
      0≤B → 0≤M → Continuous u → Continuous f →
      (∀x,|u x|≤B) → (∀x∈Ω,sourceWeight (δ^2) ξ x*|f x|≤M) →
      C2WeakOn Ω u (coefficient δ ξ)
        (fun x=>-(f x+∑j,c j*source hδ ξ j x)) →
      Metric.closedBall ξ ((2*(δ*Real.exp 1))*Real.exp T)⊆Ω →
      ‖c‖≤C*(B/T+M) := by
  let K := MixedInverse.boundConstant
  let D := LogDefectL1.defectConstant
  let S := SourceNormDual.mass
  have hK : 0<K := MixedInverse.boundConstant_pos
  have hD : 0≤D := LogDefectL1.defectConstant_nonneg
  have hS : 0<S := SourceNormDual.mass_pos
  refine ⟨K*(D+S)+1,by positivity,?_⟩
  intro Ω δ T hδ hT ξ u f c B M hB hM hu hf hb hs hw hball
  have ha : δ≤2*(δ*Real.exp 1) := by
    have he := Real.one_le_exp (by norm_num : (0:ℝ)≤1)
    nlinarith
  have hrow (i : Fin 3) : |MixedInverse.operator hδ T ξ c i|≤B*D/T+S*M := by
    have hdef := LogDefectL1.pairing_bound hδ ha hT hB ξ i hu hb
    have hsrc := SourceNormDual.pairing_bound hδ ξ hM hf
      (MixedGram.test_smooth hδ hT ξ i 2).continuous (MixedGram.test_compact hδ hT ξ i)
      (MixedTests.test_abs_le hδ T ξ i)
      (fun x hx=>hs x (hball (MixedGram.test_tsupport hδ hT ξ i hx)))
    rw [MixedInverse.operator_apply,AugmentedTestIdentity.identity hδ hT ξ c hu hf hw hball]
    apply (abs_sub _ _).trans
    exact add_le_add hdef hsrc
  have hnorm : ‖MixedInverse.operator hδ T ξ c‖≤B*D/T+S*M := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    simpa only [Real.norm_eq_abs] using hrow i
  have H := (MixedInverse.norm_le hδ hT ξ c).trans
    (mul_le_mul_of_nonneg_left hnorm hK.le)
  have hbt : 0≤B/T := div_nonneg hB hT.le
  have he : B*D/T+S*M≤(D+S)*(B/T+M) := by
    have H1 := mul_nonneg hD hM
    have H2 := mul_nonneg hS.le hbt
    calc
      _ ≤ (B*D/T+S*M)+(D*M+S*(B/T)) := le_add_of_nonneg_right (add_nonneg H1 H2)
      _ = _ := by ring
  calc
    ‖c‖ ≤ K*(B*D/T+S*M) := H
    _ ≤ K*((D+S)*(B/T+M)) := mul_le_mul_of_nonneg_left he hK.le
    _ ≤ (K*(D+S)+1)*(B/T+M) := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hbt hM)

end PDELibNextR36.MultiplierEstimate
