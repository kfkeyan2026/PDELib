import PDELibNextR19.Bubble.HighUniquenessBasis
import PDELibNextR10.Bubble.OrthogonalUniform

/-!
# Bounded classical uniqueness in the translation channel

Original private PDELib R19 proofs by OpenAI Codex, 2026. Reuses the actual
R7 fundamental solutions and compact source response, R9 response Gram, and
R10 estimates, preserving their recorded authorship and mathlib acknowledgments.
The actual ODE derives the fundamental coefficients. Boundedness excludes the
inward growing mode; no derivative bound or endpoint Wronskian limit is assumed.
These are classical logarithmic half-line statements, not general-domain weak
PDE uniqueness. Private research use; no external publication.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PDELibNextR19.TranslationUniqueness
open PDELibBubble.Jacobi (prim p)
open PDELibNextR7.TranslationGreen
open PDELibNextR7.TranslationCutoff (source source_continuous)
open PDELibNextR9.OrthogonalKernel
open PDELibNextR10.OrthogonalUniqueness (responseSlope response_deriv response_second_deriv)
open PDELibNextR10.OrthogonalUniform (beta response_abs_le)

/-- The actual inward growing mode has a nonzero weighted limit. -/
theorem weighted_h_limit :
    Tendsto (fun t => Real.exp t*h t) atBot (𝓝 (-(1:ℝ)/4)) := by
  have E : Tendsto (fun t : ℝ => t*Real.exp t) atBot (𝓝 0) := by
    have H := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_neg_atBot_atTop
    simpa using H.neg
  have A (t : ℝ) : Real.exp t*h t = ((Real.exp t)^2-1)/4+(t*Real.exp t)*w t/2 := by
    unfold h s
    rw [Real.exp_neg]
    field_simp
  simp_rw [A]
  convert ((Real.tendsto_exp_atBot.pow 2).sub_const 1).div_const 4 |>.add
    ((E.mul PDELibNextR8.TranslationHalfLine.w_tendsto_zero).div_const 2) using 1
  norm_num

/-- Conserved coefficients, computed at the outer endpoint, follow from the ODE. -/
theorem homogeneous_representation {T t : ℝ} {u du : ℝ → ℝ}
    (D : ∀ x≤T, HasDerivAt u (du x) x)
    (DD : ∀ x≤T, HasDerivAt du ((1-2*p x)*u x) x) (ht : t≤T) :
    u t = (u T*dh T-du T*h T)*w t+(w T*du T-dw T*u T)*h t := by
  have A := ODEBasis.mixed_wronskian_const D DD
    (fun x _ => h_deriv x) (fun x _ => dh_deriv x) ht
  have B := ODEBasis.mixed_wronskian_const (fun x _ => w_deriv x)
    (fun x _ => dw_deriv x) D DD ht
  rw [←A,←B]
  linear_combination -u t*wronskian t

/-- Bounded classical solutions contain only the regular translation mode. -/
theorem homogeneous_bounded_span {T M : ℝ} {u du : ℝ → ℝ}
    (D : ∀ x≤T, HasDerivAt u (du x) x)
    (DD : ∀ x≤T, HasDerivAt du ((1-2*p x)*u x) x)
    (hb : ∀ t≤T, |u t|≤M) :
    ∃ A : ℝ, ∀ t≤T, u t=A*w t := by
  have EU : Tendsto (fun t => Real.exp t*u t) atBot (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun t => Real.exp t*M) atBot (𝓝 0) by
      simpa using Real.tendsto_exp_atBot.mul_const M)
    filter_upwards [eventually_le_atBot T] with t ht
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] using
      mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos t).le
  have EW : Tendsto (fun t => Real.exp t*w t) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.mul PDELibNextR8.TranslationHalfLine.w_tendsto_zero
  let A := u T*dh T-du T*h T
  let B := w T*du T-dw T*u T
  have E : Tendsto (fun t => Real.exp t*u t) atBot (𝓝 (A*0+B*(-1/4))) := by
    apply ((EW.const_mul A).add (weighted_h_limit.const_mul B)).congr'
    filter_upwards [eventually_le_atBot T] with t ht
    rw [homogeneous_representation D DD ht]
    dsimp [A,B]
    ring
  have B0 : B=0 := by
    have Z := tendsto_nhds_unique EU E
    linarith
  refine ⟨A,fun t ht => ?_⟩
  simpa only [show w T*du T-dw T*u T=B from rfl,B0,zero_mul,add_zero] using
    homogeneous_representation D DD ht

/-- Zero outer trace eliminates the remaining regular mode. -/
theorem homogeneous_zero {T M : ℝ} {u du : ℝ → ℝ}
    (D : ∀ x≤T, HasDerivAt u (du x) x)
    (DD : ∀ x≤T, HasDerivAt du ((1-2*p x)*u x) x)
    (hb : ∀ t≤T, |u t|≤M) (htrace : u T=0) : ∀ t≤T, u t=0 := by
  obtain ⟨A,HA⟩ := homogeneous_bounded_span D DD hb
  have A0 : A=0 := (mul_eq_zero.mp ((HA T le_rfl).symm.trans htrace)).resolve_right (w_pos T).ne'
  intro t ht
  simp only [HA t ht,A0,zero_mul]

/-- The actual compact moment only depends on the profile on its support. -/
theorem pairing_congr {u v : ℝ → ℝ} (heq : ∀ t∈Icc (-1:ℝ) 1, u t=v t) :
    pairing u=pairing v := by
  unfold pairing prim
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at ht
  simp only [Pi.mul_apply,heq t ht]

/-- Boundedness, actual ODE, trace and actual solution moment close the kernel. -/
theorem augmented_zero {T c M : ℝ} {u du : ℝ → ℝ} (hT : 1≤T)
    (D : ∀ x≤T, HasDerivAt u (du x) x)
    (DD : ∀ x≤T, HasDerivAt du ((1-2*p x)*u x-c*source x) x)
    (hb : ∀ t≤T, |u t|≤M) (htrace : u T=0) (hm : pairing u=0) :
    c=0 ∧ ∀ t≤T, u t=0 := by
  let v : ℝ → ℝ := fun t => u t+c*response T t
  let dv : ℝ → ℝ := fun t => du t+c*responseSlope T t
  have DV : ∀ x≤T, HasDerivAt v (dv x) x := fun x hx =>
    (D x hx).add ((response_deriv T x).const_mul c)
  have DDV : ∀ x≤T, HasDerivAt dv ((1-2*p x)*v x) x := by
    intro x hx
    convert (DD x hx).add ((response_second_deriv T x).const_mul c) using 1
    dsimp [v]
    ring
  have BV : ∀ t≤T, |v t|≤M+|c| *beta T := by
    intro t ht
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (hb t ht) (mul_le_mul_of_nonneg_left (response_abs_le hT ht) (abs_nonneg c))
  have VT : v T=0 := by simp [v,response,htrace,PDELibNextR7.TranslationGreen.trace]
  have V0 := homogeneous_zero DV DDV BV VT
  have U : ∀ t≤T, u t=(-c)*response T t := by
    intro t ht
    have H := V0 t ht
    dsimp [v] at H
    linarith
  have UM : pairing u=(-c)*responseGram T := by
    calc
      _ = pairing (fun t => (-c)*response T t) := pairing_congr (fun t ht => U t (ht.2.trans hT))
      _ = (-c)*responseGram T := by
        unfold pairing responseGram prim
        simp only [Pi.mul_apply]
        simp_rw [show ∀ t, source t*((-c)*response T t)=(-c)*(source t*response T t) by intro t;ring]
        exact intervalIntegral.integral_const_mul _ _
  have C0 : c=0 := by
    have N := (mul_eq_zero.mp (UM.symm.trans hm)).resolve_right (responseGram_neg hT).ne
    linarith
  exact ⟨C0,fun t ht => by simpa only [C0,neg_zero,zero_mul] using U t ht⟩

/-- Subtraction needs continuity only on the compact moment support. -/
theorem pairing_sub_on {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc (-1:ℝ) 1)) (hv : ContinuousOn v (Icc (-1:ℝ) 1)) :
    pairing (fun t => u t-v t)=pairing u-pairing v := by
  have iu := (source_continuous.continuousOn.mul hu).intervalIntegrable_of_Icc
    (μ:=volume) (by norm_num : (-1:ℝ)≤1)
  have iv := (source_continuous.continuousOn.mul hv).intervalIntegrable_of_Icc
    (μ:=volume) (by norm_num : (-1:ℝ)≤1)
  unfold pairing prim
  simp only [Pi.mul_apply,mul_sub]
  exact intervalIntegral.integral_sub iu iv

/-- Two bounded classical profiles with the same source, trace and compact
moment have the same multiplier and agree on the whole inward half-line. -/
theorem same_source {T c b Mu Mv : ℝ} {g u du v dv : ℝ → ℝ} (hT : 1≤T)
    (DU : ∀ x≤T, HasDerivAt u (du x) x)
    (DDU : ∀ x≤T, HasDerivAt du ((1-2*p x)*u x+g x-c*source x) x)
    (DV : ∀ x≤T, HasDerivAt v (dv x) x)
    (DDV : ∀ x≤T, HasDerivAt dv ((1-2*p x)*v x+g x-b*source x) x)
    (BU : ∀ t≤T, |u t|≤Mu) (BV : ∀ t≤T, |v t|≤Mv)
    (htrace : u T=v T) (hm : pairing u=pairing v) :
    c=b ∧ ∀ t≤T, u t=v t := by
  have CU : ContinuousOn u (Icc (-1:ℝ) 1) :=
    fun t ht => (DU t (ht.2.trans hT)).continuousAt.continuousWithinAt
  have CV : ContinuousOn v (Icc (-1:ℝ) 1) :=
    fun t ht => (DV t (ht.2.trans hT)).continuousAt.continuousWithinAt
  have D : ∀ x≤T, HasDerivAt (fun t => u t-v t) (du x-dv x) x :=
    fun x hx => (DU x hx).sub (DV x hx)
  have DD : ∀ x≤T, HasDerivAt (fun t => du t-dv t)
      ((1-2*p x)*(u x-v x)-(c-b)*source x) x := by
    intro x hx
    convert (DDU x hx).sub (DDV x hx) using 1
    ring
  have B : ∀ t≤T, |u t-v t|≤Mu+Mv :=
    fun t ht => (abs_sub _ _).trans (add_le_add (BU t ht) (BV t ht))
  have Mom : pairing (fun t => u t-v t)=0 := by rw [pairing_sub_on CU CV,hm,sub_self]
  obtain ⟨C,U⟩ := augmented_zero hT D DD B (sub_eq_zero.mpr htrace) Mom
  exact ⟨sub_eq_zero.mp C,fun t ht => sub_eq_zero.mp (U t ht)⟩

end PDELibNextR19.TranslationUniqueness
