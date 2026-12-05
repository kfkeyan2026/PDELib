import PDELibNextR7.Bubble.TranslationGreen
import PDELib.External.DifferentialGeometry.Analysis.Calculus.SecondDerivative.Minimum

/-!
# Coercive outer-interval comparison for the actual translation potential

Original private PDELib proofs, 2026. The local second-derivative extremum
criterion is reused from the attributed DifferentialGeometry adaptation above.
The compact-interval comparison applies to actual scalar derivatives; the
positive potential bound is proved for the explicit Liouville Jacobi potential.
No inverse norm or abstract maximum principle is assumed.
-/
noncomputable section
open Real Set Filter Topology
namespace PDELibNextR11.TranslationMaximum

private theorem second_deriv_nonpos {f : ℝ → ℝ} {x : ℝ}
    (hmax : IsLocalMax f x) (hc : ContinuousAt f x) :
    deriv (deriv f) x ≤ 0 := by
  have H := PDELib.External.DifferentialGeometry.Analysis.second_deriv_nonneg_of_isLocalMin
    hmax.neg hc.neg
  simpa only [deriv.fun_neg', deriv.fun_neg, neg_nonneg] using H

/-- Positive zeroth-order coefficient prevents an interior maximum above the
boundary and source thresholds. Only the actual differential equation is used. -/
theorem upper_bound {a b c M B : ℝ} {f V g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hc : 0<c) (_hM : 0≤M) (hB : 0≤B)
    (hV : ∀ x∈Ioo a b, c≤V x)
    (hg : ∀ x∈Ioo a b, |g x|≤M)
    (hODE : ∀ x∈Ioo a b, deriv (deriv f) x=V x*f x+g x)
    (ha : f a≤B) (hb : f b≤B) {x : ℝ} (hx : x∈Icc a b) :
    f x≤max B (M/c) := by
  by_contra H
  have Hx : max B (M/c)<f x := lt_of_not_ge H
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ hf
  have Hxy : f x≤f y := hm hx
  have HB : B<f y := lt_of_le_of_lt (le_max_left _ _) (Hx.trans_le Hxy)
  have HM : M/c<f y := lt_of_le_of_lt (le_max_right _ _) (Hx.trans_le Hxy)
  have hya : a<y := lt_of_le_of_ne hy.1 (by intro E;subst y;linarith)
  have hyb : y<b := lt_of_le_of_ne hy.2 (by intro E;subst y;linarith)
  have hyi : y∈Ioo a b := ⟨hya,hyb⟩
  have hn : Icc a b∈𝓝 y := Icc_mem_nhds hya hyb
  have L : IsLocalMax f y := hm.isLocalMax hn
  have C : ContinuousAt f y := (hf y hy).continuousAt hn
  have S := second_deriv_nonpos L C
  rw [hODE y hyi] at S
  have F : 0<f y := lt_of_le_of_lt hB HB
  have P := mul_le_mul_of_nonneg_right (hV y hyi) F.le
  have G := neg_le_of_abs_le (hg y hyi)
  have Q : M<c*f y := by simpa only [mul_comm] using (div_lt_iff₀ hc).mp HM
  nlinarith

/-- A true sup-norm estimate for the scalar ODE on any compact outer interval. -/
theorem abs_bound {a b c M B : ℝ} {f V g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hc : 0<c) (hM : 0≤M) (hB : 0≤B)
    (hV : ∀ x∈Ioo a b, c≤V x)
    (hg : ∀ x∈Ioo a b, |g x|≤M)
    (hODE : ∀ x∈Ioo a b, deriv (deriv f) x=V x*f x+g x)
    (ha : |f a|≤B) (hb : |f b|≤B) {x : ℝ} (hx : x∈Icc a b) :
    |f x|≤max B (M/c) := by
  have A := upper_bound hf hc hM hB hV hg hODE
    (le_of_abs_le ha) (le_of_abs_le hb) hx
  have N : ∀ y∈Ioo a b,
      deriv (deriv (fun z => -f z)) y=V y*(-f y)+(-g y) := by
    intro y hy
    simp only [deriv.fun_neg',deriv.fun_neg,hODE y hy]
    ring
  have C := upper_bound hf.neg hc hM hB hV
    (fun y hy => by simpa only [abs_neg] using hg y hy) N
    (neg_le.mp (neg_le_of_abs_le ha)) (neg_le.mp (neg_le_of_abs_le hb)) hx
  change -f x≤max B (M/c) at C
  exact abs_le.mpr ⟨by linarith,A⟩

open PDELibBubble.Jacobi (p z)

/-- Beyond log-radius 2 the actual Liouville translation potential is uniformly
positive. The fixed constant is derived from elementary exponential bounds. -/
theorem potential_quarter {t : ℝ} (ht : 2≤t) : (1/4:ℝ)≤1-2*p t := by
  have E2 : 3≤Real.exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
  have E4 : (9:ℝ)≤Real.exp 4 := by
    rw [show (4:ℝ)=2+2 by norm_num,Real.exp_add]
    nlinarith [Real.exp_pos 2]
  have E : (9:ℝ)≤Real.exp (2*t) := E4.trans (Real.exp_le_exp.mpr (by linarith))
  have Z : (4/5:ℝ)≤z t := by
    unfold z
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  unfold p
  nlinarith

/-- Direct outer estimate for the actual translation-channel equation. -/
theorem translation_outer_bound {T M B : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 2 T)) (hM : 0≤M) (hB : 0≤B)
    (hg : ∀ x∈Ioo 2 T, |g x|≤M)
    (hODE : ∀ x∈Ioo 2 T, deriv (deriv f) x=(1-2*p x)*f x+g x)
    (ha : |f 2|≤B) (hb : |f T|≤B) {x : ℝ} (hx : x∈Icc 2 T) :
    |f x|≤max B (4*M) := by
  simpa only [show M/(1/4:ℝ)=4*M by ring] using
    abs_bound hf (by norm_num : (0:ℝ)<1/4) hM hB
      (fun y hy => potential_quarter hy.1.le) hg hODE ha hb hx

end PDELibNextR11.TranslationMaximum
