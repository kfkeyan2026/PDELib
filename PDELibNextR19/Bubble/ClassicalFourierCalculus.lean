import PDELibNextR13.Bubble.PolarDifferential
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Classical polar Fourier differentiation and periodic integration by parts

Original private PDELib R19 proofs by OpenAI Codex (2026). The coefficient is the actual
normalized angular integral. Mathlib authors supply parametric integration and
one-dimensional integration by parts; R13 supplies the physical polar map.
No coefficient ODE is assumed. This file concerns classical C² functions.
Private research use; no external publication. Inherited source notices and
Mathlib authorship acknowledgments remain in force.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace PDELibNextR19.ClassicalFourierCalculus
open PDELibNextR12.GeneralWeakTest

def average (Φ : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1/Real.pi) * ∫ θ in (0:ℝ)..2*Real.pi, Φ (t,θ)*k θ

theorem radial_hasDerivAt {Φ : ℝ × ℝ → ℝ} (hΦ : Differentiable ℝ Φ) (t θ : ℝ) :
    HasDerivAt (fun s => Φ (s,θ)) (first true Φ (t,θ)) t :=
  (hΦ (t,θ)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))

theorem angular_hasDerivAt {Φ : ℝ × ℝ → ℝ} (hΦ : Differentiable ℝ Φ) (t θ : ℝ) :
    HasDerivAt (fun s => Φ (t,s)) (first false Φ (t,θ)) θ :=
  (hΦ (t,θ)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))

/-- Parameter differentiation of the actual angular integral. -/
theorem interval_hasDerivAt {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) (t : ℝ) :
    HasDerivAt (fun s => ∫ θ in (0:ℝ)..2*Real.pi, Φ (s,θ))
      (∫ θ in (0:ℝ)..2*Real.pi, first true Φ (t,θ)) t := by
  have H := hasFDerivAt_integral_of_contDiffOn (𝕜:=ℝ) (μ:=volume)
    (f:=fun s θ => Φ (s,θ)) (x₀:=t) (u:=univ) (k:=Icc (0:ℝ) (2*Real.pi))
    (s:=Ioc (0:ℝ) (2*Real.pi)) (by simp) isCompact_Icc
    measure_Ioc_lt_top.ne Ioc_subset_Icc_self hΦ.contDiffOn
  have E (θ : ℝ) : fderiv ℝ (fun s => Φ (s,θ)) t =
      (1 : ℝ →L[ℝ] ℝ).smulRight (first true Φ (t,θ)) :=
    (radial_hasDerivAt (hΦ.differentiable one_ne_zero) t θ).hasFDerivAt.fderiv
  simp_rw [E] at H
  have hi : IntegrableOn (fun θ =>
      (1 : ℝ →L[ℝ] ℝ).smulRight (first true Φ (t,θ))) (Ioc (0:ℝ) (2*Real.pi)) := by
    apply Continuous.integrableOn_Ioc
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      (((first_contDiff true hΦ (m:=0) (by norm_num)).continuous).comp
        (continuous_const.prodMk continuous_id))
  have H' := H.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hi] at H'
  simpa only [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*Real.pi),
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] using H'

/-- A C¹ angular weight gives the actual derivative of its Fourier average. -/
theorem average_hasDerivAt {Φ : ℝ × ℝ → ℝ} {k : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hk : ContDiff ℝ 1 k) (t : ℝ) :
    HasDerivAt (average Φ k) (average (first true Φ) k t) t := by
  have hΨ : ContDiff ℝ 1 (fun z : ℝ×ℝ => Φ z*k z.2) :=
    hΦ.mul (hk.comp contDiff_snd)
  have E (θ : ℝ) : first true (fun z : ℝ×ℝ => Φ z*k z.2) (t,θ) =
      first true Φ (t,θ)*k θ := by
    rw [←first_true (hΨ.differentiable one_ne_zero)]
    exact ((radial_hasDerivAt (hΦ.differentiable one_ne_zero) t θ).mul_const (k θ)).deriv
  have H := (interval_hasDerivAt hΨ t).const_mul (1/Real.pi)
  simp_rw [E] at H
  exact H

/-- Both derivatives are computed from the actual C² integrand. -/
theorem average_twice_hasDerivAt {Φ : ℝ × ℝ → ℝ} {k : ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hk : ContDiff ℝ 1 k) (t : ℝ) :
    HasDerivAt (average Φ k) (average (first true Φ) k t) t ∧
    HasDerivAt (average (first true Φ) k) (average (second true Φ) k t) t := by
  exact ⟨average_hasDerivAt (hΦ.of_le (by norm_num)) hk t,
    average_hasDerivAt (first_contDiff true hΦ (by norm_num)) hk t⟩

/-- Two ordinary integrations by parts, with every boundary cancellation explicit. -/
theorem integral_second_transfer {f f₁ f₂ k k₁ k₂ : ℝ → ℝ}
    (hf : ∀θ, HasDerivAt f (f₁ θ) θ) (hf₁ : ∀θ, HasDerivAt f₁ (f₂ θ) θ)
    (hk : ∀θ, HasDerivAt k (k₁ θ) θ) (hk₁ : ∀θ, HasDerivAt k₁ (k₂ θ) θ)
    (hf₂ : Continuous f₂) (hk₂ : Continuous k₂)
    (ef : f (2*Real.pi)=f 0) (ef₁ : f₁ (2*Real.pi)=f₁ 0)
    (ek : k (2*Real.pi)=k 0) (ek₁ : k₁ (2*Real.pi)=k₁ 0) :
    (∫θ in (0:ℝ)..2*Real.pi, f₂ θ*k θ) =
      ∫θ in (0:ℝ)..2*Real.pi, f θ*k₂ θ := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun θ => (hf θ).continuousAt
  have cf₁ : Continuous f₁ := continuous_iff_continuousAt.mpr fun θ => (hf₁ θ).continuousAt
  have ck : Continuous k := continuous_iff_continuousAt.mpr fun θ => (hk θ).continuousAt
  have ck₁ : Continuous k₁ := continuous_iff_continuousAt.mpr fun θ => (hk₁ θ).continuousAt
  have H₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=(0:ℝ)) (b:=2*Real.pi) ck.continuousOn cf₁.continuousOn
    (fun θ _ => hk θ) (fun θ _ => hf₁ θ)
    (ck₁.intervalIntegrable _ _) (hf₂.intervalIntegrable _ _)
  have H₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=(0:ℝ)) (b:=2*Real.pi) ck₁.continuousOn cf.continuousOn
    (fun θ _ => hk₁ θ) (fun θ _ => hf θ)
    (hk₂.intervalIntegrable _ _) (cf₁.intervalIntegrable _ _)
  rw [ek,ef₁,sub_self] at H₁
  rw [ek₁,ef,sub_self] at H₂
  simp only [zero_sub] at H₁ H₂
  rw [H₂,neg_neg] at H₁
  simpa only [mul_comm] using H₁

/-- `true` is cosine, `false` is sine. -/
def trig (b : Bool) (n : ℕ) (θ : ℝ) : ℝ :=
  if b then Real.cos ((n:ℝ)*θ) else Real.sin ((n:ℝ)*θ)

def trigD (b : Bool) (n : ℕ) (θ : ℝ) : ℝ :=
  if b then -(n:ℝ)*Real.sin ((n:ℝ)*θ) else (n:ℝ)*Real.cos ((n:ℝ)*θ)

theorem trig_contDiff (b : Bool) (n : ℕ) {m : ℕ∞ω} : ContDiff ℝ m (trig b n) := by
  cases b <;> unfold trig <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem trig_hasDerivAt (b : Bool) (n : ℕ) (θ : ℝ) :
    HasDerivAt (trig b n) (trigD b n θ) θ := by
  have H : HasDerivAt (fun y : ℝ => (n:ℝ)*y) (n:ℝ) θ := by
    simpa only [mul_one,id_eq] using (hasDerivAt_id θ).const_mul (n:ℝ)
  cases b
  · change HasDerivAt (fun y => Real.sin ((n:ℝ)*y)) ((n:ℝ)*Real.cos ((n:ℝ)*θ)) θ
    convert H.sin using 1; ring
  · change HasDerivAt (fun y => Real.cos ((n:ℝ)*y)) (-(n:ℝ)*Real.sin ((n:ℝ)*θ)) θ
    convert H.cos using 1; ring

theorem trigD_hasDerivAt (b : Bool) (n : ℕ) (θ : ℝ) :
    HasDerivAt (trigD b n) (-((n:ℝ)^2)*trig b n θ) θ := by
  have H : HasDerivAt (fun y : ℝ => (n:ℝ)*y) (n:ℝ) θ := by
    simpa only [mul_one,id_eq] using (hasDerivAt_id θ).const_mul (n:ℝ)
  cases b
  · change HasDerivAt (fun y => (n:ℝ)*Real.cos ((n:ℝ)*y))
      (-((n:ℝ)^2)*Real.sin ((n:ℝ)*θ)) θ
    convert H.cos.const_mul (n:ℝ) using 1; ring
  · change HasDerivAt (fun y => -(n:ℝ)*Real.sin ((n:ℝ)*y))
      (-((n:ℝ)^2)*Real.cos ((n:ℝ)*θ)) θ
    convert H.sin.const_mul (-(n:ℝ)) using 1; ring

theorem trig_endpoints (b : Bool) (n : ℕ) :
    trig b n (2*Real.pi)=trig b n 0 ∧ trigD b n (2*Real.pi)=trigD b n 0 := by
  have S : Real.sin ((n:ℝ)*(2*Real.pi))=0 := by
    simpa using Real.sin_nat_mul_two_pi_sub 0 n
  cases b <;> simp [trig,trigD,S,Real.cos_nat_mul_two_pi]

/-- The actual second angular derivative transfers to the trigonometric eigenfunction. -/
theorem average_angular_second {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (b : Bool) (n : ℕ) (t : ℝ)
    (he : Φ (t,2*Real.pi)=Φ (t,0))
    (he₁ : first false Φ (t,2*Real.pi)=first false Φ (t,0)) :
    average (second false Φ) (trig b n) t = -((n:ℝ)^2)*average Φ (trig b n) t := by
  have H := integral_second_transfer
    (angular_hasDerivAt (hΦ.differentiable (by norm_num)) t)
    (angular_hasDerivAt ((first_contDiff false hΦ (m:=1) (by norm_num)).differentiable
      one_ne_zero) t)
    (trig_hasDerivAt b n) (trigD_hasDerivAt b n)
    ((second_continuous false hΦ).comp (continuous_const.prodMk continuous_id))
    (continuous_const.mul (trig_contDiff b n (m:=0)).continuous)
    he he₁ (trig_endpoints b n).1 (trig_endpoints b n).2
  unfold average second
  rw [H]
  simp_rw [show ∀θ, Φ (t,θ)*(-((n:ℝ)^2)*trig b n θ) =
    -((n:ℝ)^2)*(Φ (t,θ)*trig b n θ) from fun θ => by ring]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Fourier averaging of the actual cylinder operator. -/
theorem average_test {Φ : ℝ×ℝ → ℝ} {k : ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hk : Continuous k) (t : ℝ) :
    average (test Φ) k t = average (second true Φ) k t +
      (2*PDELibBubble.Jacobi.p t)*average Φ k t + average (second false Φ) k t := by
  have hi₁ : IntervalIntegrable (fun θ => second true Φ (t,θ)*k θ) volume 0 (2*Real.pi) :=
    (((second_continuous true hΦ).comp
      ((continuous_const (y:=t)).prodMk continuous_id)).mul hk).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun θ => Φ (t,θ)*k θ) volume 0 (2*Real.pi) :=
    ((hΦ.continuous.comp
      ((continuous_const (y:=t)).prodMk continuous_id)).mul hk).intervalIntegrable _ _
  have hi₃ : IntervalIntegrable (fun θ => second false Φ (t,θ)*k θ) volume 0 (2*Real.pi) :=
    (((second_continuous false hΦ).comp
      ((continuous_const (y:=t)).prodMk continuous_id)).mul hk).intervalIntegrable _ _
  unfold average test
  simp_rw [add_mul, show ∀θ, (2*PDELibBubble.Jacobi.p t*Φ (t,θ))*k θ =
    (2*PDELibBubble.Jacobi.p t)*(Φ (t,θ)*k θ) from fun θ => by ring]
  rw [intervalIntegral.integral_add (hi₁.add (hi₂.const_mul (2*PDELibBubble.Jacobi.p t))) hi₃,
    intervalIntegral.integral_add hi₁ (hi₂.const_mul (2*PDELibBubble.Jacobi.p t)),intervalIntegral.integral_const_mul]
  ring

end PDELibNextR19.ClassicalFourierCalculus

namespace PDELibNextR19.ClassicalFourier
open PDELibNextR12.GeneralWeakTest
open PDELibNextR13.PolarDifferential
open PDELibNextR19.ClassicalFourierCalculus

def coefficient (δ : ℝ) (ξ : ℂ) (u : ℂ → ℝ) (b : Bool) (n : ℕ) : ℝ → ℝ :=
  average (pullback δ ξ u) (trig b n)

def coefficientD (δ : ℝ) (ξ : ℂ) (u : ℂ → ℝ) (b : Bool) (n : ℕ) : ℝ → ℝ :=
  average (first true (pullback δ ξ u)) (trig b n)

def coefficientDD (δ : ℝ) (ξ : ℂ) (u : ℂ → ℝ) (b : Bool) (n : ℕ) : ℝ → ℝ :=
  average (second true (pullback δ ξ u)) (trig b n)

theorem coefficient_hasDerivAt (δ : ℝ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u) (b : Bool) (n : ℕ) (t : ℝ) :
    HasDerivAt (coefficient δ ξ u b n) (coefficientD δ ξ u b n t) t :=
  (average_twice_hasDerivAt (pullback_contDiff δ ξ hu) (trig_contDiff b n) t).1

theorem coefficientD_hasDerivAt (δ : ℝ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u) (b : Bool) (n : ℕ) (t : ℝ) :
    HasDerivAt (coefficientD δ ξ u b n) (coefficientDD δ ξ u b n t) t :=
  (average_twice_hasDerivAt (pullback_contDiff δ ξ hu) (trig_contDiff b n) t).2

theorem pullback_angular_first (δ : ℝ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u) (t θ : ℝ) :
    first false (pullback δ ξ u) (t,θ) =
      fderiv ℝ u (point δ ξ t θ) (tangent δ t θ) := by
  exact (angular_hasDerivAt ((pullback_contDiff δ ξ hu).differentiable
    (by norm_num)) t θ).unique
    ((hu.differentiable (by norm_num) (point δ ξ t θ)).hasFDerivAt.comp_hasDerivAt θ
      (angular_point δ ξ t θ))

/-- Periodicity of both the actual pullback and its actual angular derivative. -/
theorem pullback_endpoints (δ : ℝ) (ξ : ℂ) {u : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u) (t : ℝ) :
    pullback δ ξ u (t,2*Real.pi)=pullback δ ξ u (t,0) ∧
    first false (pullback δ ξ u) (t,2*Real.pi)=
      first false (pullback δ ξ u) (t,0) := by
  constructor
  · simp [pullback,point,ray]
  · rw [pullback_angular_first δ ξ hu,pullback_angular_first δ ξ hu]
    simp [point,ray,tangent]

/-- Actual physical PDE implies the actual coefficient ODE; no coefficient equation is assumed. -/
theorem coefficient_equation {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {u F : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u) (b : Bool) (n : ℕ) (t : ℝ)
    (hPDE : ∀θ, Laplacian.laplacian u (point δ ξ t θ) +
      Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ (point δ ξ t θ)) *
        u (point δ ξ t θ) = F (point δ ξ t θ)) :
    coefficientDD δ ξ u b n t = ((n:ℝ)^2-2*PDELibBubble.Jacobi.p t)*
      coefficient δ ξ u b n t + PDELibNextR8.FourierSource.angularSource δ ξ F (trig b n) t := by
  have hp := pullback_contDiff δ ξ hu
  have H := average_test hp (trig_contDiff b n (m:=0)).continuous t
  have E : ClassicalFourierCalculus.average (test (pullback δ ξ u)) (trig b n) t =
      PDELibNextR8.FourierSource.angularSource δ ξ F (trig b n) t := by
    unfold ClassicalFourierCalculus.average PDELibNextR8.FourierSource.angularSource
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [physical_adjoint_pullback hδ ξ hu,hPDE θ,point_eq_circlePoint]
  rw [E,average_angular_second hp b n t (pullback_endpoints δ ξ hu t).1
    (pullback_endpoints δ ξ hu t).2] at H
  change _ = coefficientDD δ ξ u b n t +
    (2*PDELibBubble.Jacobi.p t)*coefficient δ ξ u b n t +
      -((n:ℝ)^2)*coefficient δ ξ u b n t at H
  nlinarith

end PDELibNextR19.ClassicalFourier
