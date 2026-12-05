module
public import PDELibNextR3.Elliptic.DirichletGreenPole
public import PDELibNextR3.Elliptic.BallGreenBoundary

/-! # Physical Dirichlet Green kernel of the Euclidean unit ball
Every interior source point is allowed, including the centre. We use Kelvin
inversion, the physical Newton point mass, and integration by parts. The sign is
for the operator −Δ and the volume measure is Lebesgue measure.
Personal research; original PDELib proof drawing on Mathlib, OpenAI/math
and the DifferentialGeometry integration-by-parts theorem. -/
@[expose] public noncomputable section
open Set Metric MeasureTheory InnerProductSpace
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELib.Elliptic.BallGreenKernel
open NewtonPotential BallInversion
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def correction (a x : X) : ℝ :=
  if a=0 then coefficient d else ‖a‖^(2-(d:ℝ))*pole (image a) x

def kernel (a x : X) : ℝ := pole a x - correction a x

theorem coefficient_pos (hd : 3 ≤ d) : 0 < coefficient d := by
  have hm : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hV : 0 < volume.real (ball (0:X) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  exact inv_pos.mpr (mul_pos (mul_pos (by linarith) hV) (by linarith))

theorem reflected_formula {a : X} (ha : a ≠ 0) (x : X) :
    kernel a x = coefficient d * (‖x-a‖^(2-(d:ℝ)) - imageDistance a x ^ (2-(d:ℝ))) := by
  rw [kernel,correction,ite_eq_right ha,imageDistance,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  simp only [pole]
  ring

theorem boundary {a x : X} (hx : ‖x‖ = 1) : kernel a x = 0 := by
  by_cases ha : a=0
  · subst a
    simp [kernel,correction,pole,hx]
  · rw [reflected_formula ha,on_sphere ha hx,sub_self,mul_zero]

theorem positive (hd : 3 ≤ d) {a x : X} (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) (hne : x ≠ a) :
    0 < kernel a x := by
  have hm : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 2-(d:ℝ) < 0 := by linarith
  by_cases hz : a=0
  · subst a
    have hs := Real.rpow_lt_rpow_of_neg (norm_pos_iff.mpr hne) hx hp
    rw [Real.one_rpow] at hs
    rw [kernel,show correction (0:X) x = coefficient d by simp [correction],pole,sub_zero]
    nlinarith [mul_pos (coefficient_pos hd) (sub_pos.mpr hs)]
  · rw [reflected_formula hz]
    exact mul_pos (coefficient_pos hd) ((kernel_sign hz ha hp).1 x hx hne)

theorem harmonic_correction {a x : X} (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) :
    HarmonicAt (correction a) x := by
  by_cases hz : a=0
  · have eq : correction a = fun _ => coefficient d := by
      funext y
      simp [correction,hz]
    rw [eq]
    exact harmonicAt_const (coefficient d)
  · have hinv : 1 < ‖BallInversion.image a‖ := by
      rw [norm_image hz]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hz)).mpr ha
    have hne : x ≠ BallInversion.image a := by rintro rfl; exact (not_lt_of_ge hx) hinv
    have eq : correction a = ‖a‖^(2-(d:ℝ)) • pole (BallInversion.image a) := by
      funext y
      simp [correction,hz]
    rw [eq]
    exact (pole_harmonic hne).const_smul

theorem harmonic_off_pole {a x : X} (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) (hne : x ≠ a) :
    HarmonicAt (kernel a) x :=
  (pole_harmonic hne).sub (harmonic_correction ha hx)

theorem test_point_source (hd : 3 ≤ d) {a : X} (ha : ‖a‖ < 1)
    {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 1) :
    ∫ x, kernel a x * (-Laplacian.laplacian φ x) = φ a := by
  let D := Laplacian.laplacian φ
  have hD : Continuous D := continuous_iff_continuousAt.mpr fun _ => hφ.contDiffAt.continuousAt_laplacian
  have hsD : tsupport D ⊆ tsupport φ := tsupport_laplacian_subset _
  have hcD : HasCompactSupport D := hc.of_isClosed_subset (isClosed_tsupport D) hsD
  have hr (x) (hx : x ∈ tsupport φ) := harmonic_correction ha (mem_ball_zero_iff.mp (hs hx)).le
  have hrint : Integrable (fun x => correction a x * D x) := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right (correction a) D).trans (subset_tsupport D))).mp
    have hcont : ContinuousOn (correction a) (tsupport D) :=
      fun x hx => (hr x (hsD hx)).1.continuousAt.continuousWithinAt
    exact (hcont.mul hD.continuousOn).integrableOn_compact hcD
  have part := integral_smul_laplacian_eq_integral_laplacian_smul (μ := volume) hφ hc
    (fun x hx => (hr x hx).1)
  have hz (x) : φ x * Laplacian.laplacian (correction a) x = 0 := by
    by_cases hx : x ∈ tsupport φ
    · simp [(hr x hx).2.self_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hzero : (∫ x, correction a x * D x) = 0 := by
    calc
      _ = ∫ x, D x • correction a x := by simp only [smul_eq_mul,mul_comm]
      _ = ∫ x, φ x • Laplacian.laplacian (correction a) x := part.symm
      _ = 0 := by simp only [smul_eq_mul,hz,integral_zero]
  have hsrc : Integrable (fun x => pole a x * (-D x)) :=
    DirichletGreen.integrable_pole_test (by omega : 1 ≤ d) a hD.neg hcD.neg
  calc
    _ = ∫ x, pole a x * (-D x) + correction a x * D x := by
      apply integral_congr_ae
      filter_upwards with x
      change (pole a x-correction a x)*(-D x) = _
      ring
    _ = _ := by rw [integral_add hsrc hrint,hzero,add_zero]; exact pole_pairing hd hφ hc a

end PDELib.Elliptic.BallGreenKernel
