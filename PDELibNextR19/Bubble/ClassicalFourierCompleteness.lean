import PDELibNextR19.Bubble.ClassicalFourierCalculus
import PDELibNextR11.Bubble.FourierReconstruction
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Pointwise uniqueness from the actual physical Fourier coefficients

Original private PDELib R19 proofs by OpenAI Codex, 2026. Reuses the R11 genuine
Fourier Hilbert reconstruction and Mathlib's faithful map from continuous circle
functions to L². The profile coefficients have the inherited 1/π normalization;
the physical source coefficients additionally carry the squared radius. These
factors are proved, not silently identified. No pointwise Fourier series
convergence or coefficient summability is assumed. Private research use only.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR19.ClassicalFourierCompleteness
open PDELibNextR13.PolarDifferential
open PDELibNextR19 ClassicalFourierCalculus
open PDELibNextR11.FourierReconstruction (Angle AngularL2)

/-- Exact conversion from the older source cosine coefficient to the actual
profile coefficient, including the squared-radius Jacobian. -/
theorem source_cosine (δ : ℝ) (ξ : ℂ) (u : C(ℂ,ℝ)) (t : ℝ) (n : ℕ) :
    PDELibNextR11.FourierReconstruction.cosine δ ξ u t n =
      (δ*Real.exp t)^2*ClassicalFourier.coefficient δ ξ u true n t := by
  unfold PDELibNextR11.FourierReconstruction.cosine
    PDELibNextR8.FourierSource.angularSource ClassicalFourier.coefficient ClassicalFourierCalculus.average pullback trig
  simp only [ite_true,Int.cast_natCast,point_eq_circlePoint]
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Exact conversion for the physical sine channel. -/
theorem source_sine (δ : ℝ) (ξ : ℂ) (u : C(ℂ,ℝ)) (t : ℝ) (n : ℕ) :
    PDELibNextR11.FourierReconstruction.sine δ ξ u t n =
      (δ*Real.exp t)^2*ClassicalFourier.coefficient δ ξ u false n t := by
  unfold PDELibNextR11.FourierReconstruction.sine
    PDELibNextR8.FourierSource.angularSource ClassicalFourier.coefficient ClassicalFourierCalculus.average pullback trig
  simp only [Bool.false_eq_true,ite_false,Int.cast_natCast,point_eq_circlePoint]
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Vanishing of the actual cosine and sine coefficients forces pointwise
vanishing on the actual physical circle. -/
theorem circle_zero {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : Continuous u) (t : ℝ)
    (hc : ∀ b n, ClassicalFourier.coefficient δ ξ u b n t = 0) :
    ∀ θ : ℝ, u (point δ ξ t θ) = 0 := by
  let U : C(ℂ,ℝ) := ⟨u,hu⟩
  have C (n : ℕ) : PDELibNextR11.FourierReconstruction.cosine δ ξ U t n = 0 := by
    rw [source_cosine]
    change (δ*Real.exp t)^2*ClassicalFourier.coefficient δ ξ u true n t = 0
    rw [hc, mul_zero]
  have S (n : ℕ) : PDELibNextR11.FourierReconstruction.sine δ ξ U t n = 0 := by
    rw [source_sine]
    change (δ*Real.exp t)^2*ClassicalFourier.coefficient δ ξ u false n t = 0
    rw [hc,mul_zero]
  have CI (n : ℤ) : PDELibNextR11.FourierReconstruction.cosine δ ξ U t n = 0 := by
    cases n with
    | ofNat n => exact C n
    | negSucc n =>
      rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega,
        PDELibNextR11.FourierReconstruction.cosine_neg]
      exact C (n+1)
  have SI (n : ℤ) : PDELibNextR11.FourierReconstruction.sine δ ξ U t n = 0 := by
    cases n with
    | ofNat n => exact S n
    | negSucc n =>
      rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega,
        PDELibNextR11.FourierReconstruction.sine_neg,S,neg_zero]
  have CZ (n : ℤ) : PDELibNextR11.FourierReconstruction.coefficient δ ξ U t n = 0 := by
    rw [PDELibNextR11.FourierReconstruction.coefficient_eq_real,CI,SI]
    simp
  have H := PDELibNextR11.FourierReconstruction.source_reconstruction δ ξ U t
  simp only [CZ,zero_smul] at H
  have L : PDELibNextR11.FourierReconstruction.sourceL2 δ ξ U t = 0 :=
    H.unique hasSum_zero
  have E : PDELibNextR11.FourierReconstruction.slice δ ξ U t = 0 := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle
    simpa only [map_zero,PDELibNextR11.FourierReconstruction.sourceL2] using L
  intro θ
  have EV := congrArg (fun f : C(PDELibNextR11.FourierReconstruction.Angle,ℂ) =>
    f (θ:PDELibNextR11.FourierReconstruction.Angle)) E
  rw [PDELibNextR11.FourierReconstruction.slice_coe] at EV
  have EZ : (δ*Real.exp t)^2*u (PDELibNextR8.FourierSource.circlePoint δ ξ t θ) = 0 := by
    exact Complex.ofReal_eq_zero.mp EV
  rw [point_eq_circlePoint]
  exact (mul_eq_zero.mp EZ).resolve_left (sq_pos_of_pos (mul_pos hδ (Real.exp_pos t))).ne'

end PDELibNextR19.ClassicalFourierCompleteness
