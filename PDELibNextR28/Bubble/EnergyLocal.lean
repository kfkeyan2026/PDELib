import PDELibNextR24.Bubble.GeneralDomainPoisson
import PDELib.External.DifferentialGeometry.Analysis.Integration.Integral.LocalIntegrationByParts

/-!
# Actual local Dirichlet energy and Caccioppoli estimates

Original private PDELib R28 proofs by OpenAI Codex /energy_bridge_r28.
We reuse the pinned DifferentialGeometry local integration-by-parts theorem
(qinz1yang, Apache-2.0; inherited provenance and notices apply), Mathlib calculus
and integration, and the actual R24 logarithmic-potential/Perron Poisson solver.
All derivatives below are actual Fréchet derivatives in the directions 1 and I.
No weak gradient or energy identity is assumed. This is a local classical
bridge, not an assertion that continuous boundary-zero fields belong to H₀¹.
Personal research use only; no external publication or transmission.
-/
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped Topology
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELibNextR28.EnergyLocal

set_option maxHeartbeats 1000000

def directional (u : ℂ → ℝ) (v : ℂ) (x : ℂ) : ℝ := fderiv ℝ u x v

def gradientPair (u v : ℂ → ℝ) (x : ℂ) : ℝ :=
  directional u 1 x * directional v 1 x + directional u Complex.I x * directional v Complex.I x

def energyDensity (u : ℂ → ℝ) (x : ℂ) : ℝ :=
  (directional u 1 x)^2 + (directional u Complex.I x)^2

theorem energyDensity_nonneg (u : ℂ → ℝ) (x : ℂ) : 0 ≤ energyDensity u x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem directional_contDiffOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (v : ℂ) : ContDiffOn ℝ 1 (directional u v) Ω :=
  (hu.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const

theorem energyDensity_continuousOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) : ContinuousOn (energyDensity u) Ω :=
  ((directional_contDiffOn hΩ hu 1).continuousOn.pow 2).add
    ((directional_contDiffOn hΩ hu Complex.I).continuousOn.pow 2)

/-- Multiplication by a genuinely interior compact cutoff gives actual
Bochner integrability even when the other field is only locally continuous. -/
theorem integrable_cutoff {Ω : Set ℂ} (hΩ : IsOpen Ω) {η w : ℂ → ℝ}
    (hη : Continuous η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω)
    (hw : ContinuousOn w Ω) : Integrable (fun x => η x * w x) := by
  exact ((hη.continuousOn.mul hw).continuous_of_tsupport_subset hΩ
    (tsupport_mul_subset_left.trans hs)).integrable_of_hasCompactSupport hc.mul_right

/-- The two genuine Cartesian directionals sum to the intrinsic complex Laplacian. -/
theorem laplacian_directionals {u : ℂ → ℝ} {x : ℂ} (hu : ContDiffAt ℝ 2 u x) :
    Laplacian.laplacian u x = directional (directional u 1) 1 x +
      directional (directional u Complex.I) Complex.I x := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he (v : ℂ) : directional (directional u v) v x =
      fderiv ℝ (fderiv ℝ u) x v v := by
    change fderiv ℝ (fun y => fderiv ℝ u y v) x v = _
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [he 1, he Complex.I]
  simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]

/-- Local first-order weak energy identity, derived from the actual classical
PDE and Fréchet derivatives; no energy-form identity is supplied. -/
theorem firstOrder {Ω : Set ℂ} (hΩ : IsOpen Ω) {u f φ : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω)
    (heq : ∀ x ∈ Ω, -Laplacian.laplacian u x = f x)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    (∫ x in Ω, gradientPair u φ x) = ∫ x in Ω, f x * φ x := by
  have hd (v : ℂ) := directional_contDiffOn hΩ hu v
  have hφd (v : ℂ) : Continuous (directional φ v) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint (v : ℂ) : Integrable (fun x => directional u v x * directional φ v x) := by
    have H := integrable_cutoff hΩ (hφd v) (hc.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hs) (hd v).continuousOn
    simpa only [mul_comm] using H
  have hdd (v : ℂ) : ContinuousOn (fun x => directional (directional u v) v x) Ω :=
    ((hd v).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hintdd (v : ℂ) : Integrable (fun x => directional (directional u v) v x * φ x) := by
    simpa only [mul_comm] using integrable_cutoff hΩ hφ.continuous hc hs (hdd v)
  have hp (v : ℂ) := integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn
    (μ := volume) hΩ (hd v) hφ hc hs v
  calc
    _ = (∫ x in Ω, directional u 1 x * directional φ 1 x) +
        ∫ x in Ω, directional u Complex.I x * directional φ Complex.I x :=
      integral_add (hint 1).integrableOn (hint Complex.I).integrableOn
    _ = -(∫ x in Ω, directional (directional u 1) 1 x * φ x) -
        ∫ x in Ω, directional (directional u Complex.I) Complex.I x * φ x := by
      rw [show (∫ x in Ω, directional u 1 x * directional φ 1 x) =
          -∫ x in Ω, directional (directional u 1) 1 x * φ x from hp 1,
        show (∫ x in Ω, directional u Complex.I x * directional φ Complex.I x) =
          -∫ x in Ω, directional (directional u Complex.I) Complex.I x * φ x from hp Complex.I]
      ring
    _ = ∫ x in Ω, -(directional (directional u 1) 1 x +
        directional (directional u Complex.I) Complex.I x) * φ x := by
      rw [show (fun x => -(directional (directional u 1) 1 x +
          directional (directional u Complex.I) Complex.I x) * φ x) =
          (fun x => -(directional (directional u 1) 1 x * φ x +
            directional (directional u Complex.I) Complex.I x * φ x)) by
        funext x; ring]
      rw [integral_neg, integral_add (hintdd 1).integrableOn
        (hintdd Complex.I).integrableOn]
      ring
    _ = _ := by
      apply setIntegral_congr_fun hΩ.measurableSet
      intro x hx
      dsimp only
      rw [← laplacian_directionals ((hu x hx).contDiffAt (hΩ.mem_nhds hx)), heq x hx]

/-- Every density in the local energy estimate is an actual integrable function. -/
theorem energy_integrable {Ω : Set ℂ} (hΩ : IsOpen Ω) {u η : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) :
    Integrable (fun x => (η x)^2 * energyDensity u x) := by
  have H := integrable_cutoff hΩ (hη.continuous.mul hη.continuous) hc.mul_right
    (tsupport_mul_subset_left.trans hs) (energyDensity_continuousOn hΩ hu)
  simpa only [pow_two, Pi.mul_apply] using H

theorem gradientPair_continuousOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {u v : ℂ → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) (hv : ContDiffOn ℝ 1 v Ω) :
    ContinuousOn (gradientPair u v) Ω := by
  have hdu (w : ℂ) : ContinuousOn (directional u w) Ω :=
    (hu.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hdv (w : ℂ) : ContinuousOn (directional v w) Ω :=
    (hv.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  exact ((hdu 1).mul (hdv 1)).add ((hdu Complex.I).mul (hdv Complex.I))

theorem cutoffGradient_integrable {Ω : Set ℂ} (hΩ : IsOpen Ω) {u η : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) :
    Integrable (fun x => η x * u x * gradientPair u η x) := by
  have H := integrable_cutoff hΩ hη.continuous hc hs
    (hu.continuousOn.mul (gradientPair_continuousOn hΩ (hu.of_le (by norm_num)) hη.contDiffOn))
  simpa only [mul_assoc, Pi.mul_apply] using H

/-- The test η²u is globally C¹ because η is compactly supported strictly
inside Ω; no regularity or extension of u through the boundary is required. -/
theorem cutoffTest_contDiff {Ω : Set ℂ} (hΩ : IsOpen Ω) {u η : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hη : ContDiff ℝ 1 η) (hs : tsupport η ⊆ Ω) :
    ContDiff ℝ 1 (fun x => (η x)^2 * u x) := by
  apply (((hη.contDiffOn.pow 2).mul (hu.of_le (by norm_num))).contDiff_of_tsupport_subset hΩ)
  exact tsupport_mul_subset_left.trans
    (show tsupport (fun x => (η x)^2) ⊆ tsupport η by
      simpa only [pow_two] using (tsupport_mul_subset_left (f := η) (g := η))) |>.trans hs

theorem directional_cutoffTest {u η : ℂ → ℝ} {x : ℂ}
    (hu : DifferentiableAt ℝ u x) (hη : DifferentiableAt ℝ η x) (v : ℂ) :
    directional (fun y => (η y)^2 * u y) v x =
      2 * η x * directional η v x * u x + (η x)^2 * directional u v x := by
  have H := (hη.hasFDerivAt.pow 2).mul hu.hasFDerivAt
  change HasFDerivAt (fun y => (η y)^2 * u y) _ x at H
  rw [directional, H.fderiv]
  simp [directional]
  ring

/-- Exact localized energy identity for the original PDE. Every term is a
true integral of the actual source, solution and first derivatives. -/
theorem cutoffIdentity {Ω : Set ℂ} (hΩ : IsOpen Ω) {u f η : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω)
    (heq : ∀ x ∈ Ω, -Laplacian.laplacian u x = f x)
    (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) :
    (∫ x in Ω, (η x)^2 * energyDensity u x) +
      2 * (∫ x in Ω, η x * u x * gradientPair u η x) =
        ∫ x in Ω, f x * ((η x)^2 * u x) := by
  have ht := cutoffTest_contDiff hΩ hu hη hs
  have htc : HasCompactSupport (fun x => (η x)^2 * u x) := by
    convert (hc.mul_right (f' := η)).mul_right (f' := u) using 1
    funext x
    simp only [Pi.mul_apply, pow_two]
  have hts : tsupport (fun x => (η x)^2 * u x) ⊆ Ω := by
    simpa only [pow_two] using
      (tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans hs) :
        tsupport (fun x => (η x * η x) * u x) ⊆ Ω)
  have H := firstOrder hΩ hu heq ht htc hts
  have he : (∫ x in Ω, gradientPair u (fun y => (η y)^2 * u y) x) =
      (∫ x in Ω, (η x)^2 * energyDensity u x) +
        2 * (∫ x in Ω, η x * u x * gradientPair u η x) := by
    calc
      _ = ∫ x in Ω, (η x)^2 * energyDensity u x +
          2 * (η x * u x * gradientPair u η x) := by
        apply setIntegral_congr_fun hΩ.measurableSet
        intro x hx
        dsimp only [gradientPair]
        rw [directional_cutoffTest ((hu x hx).contDiffAt (hΩ.mem_nhds hx) |>.differentiableAt (by norm_num))
            (hη.differentiable one_ne_zero x) 1,
          directional_cutoffTest ((hu x hx).contDiffAt (hΩ.mem_nhds hx) |>.differentiableAt (by norm_num))
            (hη.differentiable one_ne_zero x) Complex.I]
        dsimp only [energyDensity]
        ring
      _ = _ := by
        rw [integral_add (energy_integrable hΩ hu hη hc hs).integrableOn
          ((cutoffGradient_integrable hΩ hu hη hc hs).integrableOn.const_mul 2), integral_const_mul]
  rw [he] at H
  exact H

/-- The cutoff-gradient error term has finite integral, proved from compact
support and the actual local derivative, rather than imposed as an estimate. -/
theorem cutoffError_integrable {Ω : Set ℂ} (hΩ : IsOpen Ω) {u η : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) :
    Integrable (fun x => (u x)^2 * energyDensity η x) := by
  have hd (v : ℂ) : Continuous (directional η v) :=
    (hη.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg : Continuous (energyDensity η) := ((hd 1).pow 2).add ((hd Complex.I).pow 2)
  have he : energyDensity η = (fun x => directional η 1 x * directional η 1 x +
      directional η Complex.I x * directional η Complex.I x) := by
    funext x
    simp only [energyDensity, pow_two]
  have hgc : HasCompactSupport (energyDensity η) := by
    rw [he]
    exact ((hc.fderiv_apply ℝ 1).mul_right).add ((hc.fderiv_apply ℝ Complex.I).mul_right)
  have hgs : tsupport (energyDensity η) ⊆ Ω := by
    rw [he]
    exact (tsupport_add _ _).trans (union_subset
      (tsupport_mul_subset_left.trans ((tsupport_fderiv_apply_subset ℝ 1).trans hs))
      (tsupport_mul_subset_left.trans ((tsupport_fderiv_apply_subset ℝ Complex.I).trans hs)))
  have H := integrable_cutoff hΩ hg hgc hgs (hu.continuousOn.pow 2)
  simpa only [Pi.pow_apply, mul_comm] using H

/-- Caccioppoli's local estimate, with the genuine source and gradient.
It is valid with arbitrary boundary data because the test is strictly interior. -/
theorem caccioppoli {Ω : Set ℂ} (hΩ : IsOpen Ω) {u f η : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hf : ContinuousOn f Ω)
    (heq : ∀ x ∈ Ω, -Laplacian.laplacian u x = f x)
    (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) :
    (∫ x in Ω, (η x)^2 * energyDensity u x) ≤
      2 * (∫ x in Ω, |f x * u x| * (η x)^2) +
      4 * (∫ x in Ω, (u x)^2 * energyDensity η x) := by
  have hE := (energy_integrable hΩ hu hη hc hs).integrableOn (s := Ω)
  have hB := (cutoffError_integrable hΩ hu hη hc hs).integrableOn (s := Ω)
  have hC := (cutoffGradient_integrable hΩ hu hη hc hs).integrableOn (s := Ω)
  have hFs : Integrable (fun x => (η x)^2 * (f x * u x)) := by
    simpa only [pow_two, Pi.mul_apply] using
      integrable_cutoff hΩ (hη.continuous.mul hη.continuous) hc.mul_right
        (tsupport_mul_subset_left.trans hs) (hf.mul hu.continuousOn)
  have hF : IntegrableOn (fun x => f x * ((η x)^2 * u x)) Ω := by
    convert hFs.integrableOn using 1
    ext x
    ring
  have hA : IntegrableOn (fun x => |f x * u x| * (η x)^2) Ω := by
    have H := integrable_cutoff hΩ (hη.continuous.mul hη.continuous) hc.mul_right
      (tsupport_mul_subset_left.trans hs) (hf.mul hu.continuousOn).abs
    convert H.integrableOn using 1
    ext x
    simp only [Pi.mul_apply, pow_two]
    ring
  have hFA : (∫ x in Ω, f x * ((η x)^2 * u x)) ≤
      ∫ x in Ω, |f x * u x| * (η x)^2 := by
    apply integral_mono hF hA
    intro x
    calc
      _ = (f x * u x) * (η x)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  have hcross : -(2 * (∫ x in Ω, η x * u x * gradientPair u η x)) ≤
      (1/2 : ℝ) * (∫ x in Ω, (η x)^2 * energyDensity u x) +
        2 * (∫ x in Ω, (u x)^2 * energyDensity η x) := by
    have H : (∫ x in Ω, -(2 * (η x * u x * gradientPair u η x))) ≤
        ∫ x in Ω, (1/2 : ℝ) * ((η x)^2 * energyDensity u x) +
          2 * ((u x)^2 * energyDensity η x) := by
      apply integral_mono (hC.const_mul 2).neg ((hE.const_mul (1/2 : ℝ)).add (hB.const_mul 2))
      intro x
      dsimp only [gradientPair, energyDensity, Pi.neg_apply, Pi.add_apply]
      nlinarith [sq_nonneg (η x * directional u 1 x + 2 * u x * directional η 1 x),
        sq_nonneg (η x * directional u Complex.I x + 2 * u x * directional η Complex.I x)]
    simpa only [integral_neg, integral_const_mul,
      integral_add (hE.const_mul (1/2 : ℝ)) (hB.const_mul 2)] using H
  have H := cutoffIdentity hΩ hu heq hη hc hs
  linarith

end PDELibNextR28.EnergyLocal
