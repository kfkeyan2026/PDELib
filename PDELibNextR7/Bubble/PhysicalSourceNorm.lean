import PDELibNextR7.Bubble.ProjectionWeightedResidual
import PDELibNextR7.Bubble.ProjectedDipole
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Compatibility of the physical source weight with the translation inverse

Original private PDELib proofs, 2026. The actual physical source weight from the
moving projected bubble is converted to the translation channel norm under
r = δ exp(t). The resulting estimate has the explicit factor 1 + max(T,0).
Consequently this is a logarithmic-loss estimate, not a scale-independent
physical inverse bound. The full-disk projected inverse additionally requires
inner-vanishing forcing; the generic projected-bubble residual need not satisfy
that condition. No general-domain inverse or nonlinear closure is asserted.
-/
noncomputable section
open Real Set MeasureTheory
namespace PDELibNextR7.PhysicalSourceNorm
open PDELibBubble.Jacobi PDELibBubble.Physical PDELibBubble.Disk

def profile (t : ℝ) := Real.exp (2*t)/(Real.sqrt (1+Real.exp (2*t)))^3

private theorem exp_two (t : ℝ) : Real.exp (2*t)=(Real.exp t)^2 := by
  rw [show 2*t=t+t by ring,Real.exp_add,pow_two]

private theorem denominator_pos (t : ℝ) : 0<(Real.sqrt (1+Real.exp (2*t)))^3 := by positivity

theorem profile_nonneg (t : ℝ) : 0≤profile t := by unfold profile;positivity

theorem profile_le_exp_two (t : ℝ) : profile t≤Real.exp (2*t) := by
  have H : 1≤Real.sqrt (1+Real.exp (2*t)) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    nlinarith [Real.exp_pos (2*t)]
  have D : 1≤(Real.sqrt (1+Real.exp (2*t)))^3 := by nlinarith [sq_nonneg (Real.sqrt (1+Real.exp (2*t))-1)]
  unfold profile
  exact div_le_self (Real.exp_pos _).le D

theorem profile_le_exp_neg (t : ℝ) : profile t≤Real.exp (-t) := by
  let s := Real.sqrt (1+Real.exp (2*t))
  have sp : 0<s := by dsimp [s];positivity
  have es : Real.exp t≤s := by
    apply (sq_le_sq₀ (Real.exp_pos t).le sp.le).mp
    rw [show s^2=1+Real.exp (2*t) from Real.sq_sqrt (by positivity),exp_two]
    linarith
  have P : (Real.exp t)^3≤s^3 := pow_le_pow_left₀ (Real.exp_pos t).le es 3
  unfold profile
  change Real.exp (2*t)/s^3≤Real.exp (-t)
  rw [Real.exp_neg]
  apply (div_le_iff₀ (pow_pos sp 3)).mpr
  rw [exp_two]
  have e : Real.exp t≠0 := (Real.exp_pos t).ne'
  calc
    _ = (Real.exp t)^3/Real.exp t := by field_simp
    _ ≤ s^3/Real.exp t := div_le_div_of_nonneg_right P (Real.exp_pos t).le
    _ = _ := by ring

theorem weight_le (t : ℝ) : TranslationGreen.weight t≤2*Real.exp |t| := by
  have E := Real.add_one_le_exp |t|
  unfold TranslationGreen.weight
  linarith

theorem weighted_negative {M t : ℝ} (hM : 0≤M) (ht : t≤0) {g : ℝ → ℝ}
    (hg : |g t|≤M*profile t) :
    TranslationGreen.weight t*|g t|≤2*M*Real.exp t := by
  have W := weight_le t
  rw [abs_of_nonpos ht] at W
  have G := hg.trans (mul_le_mul_of_nonneg_left (profile_le_exp_two t) hM)
  have E : Real.exp (-t)*Real.exp (2*t)=Real.exp t := by rw [←Real.exp_add];congr 1;ring
  calc
    _ ≤ (2*Real.exp (-t))*(M*Real.exp (2*t)) :=
      mul_le_mul W G (abs_nonneg _) (by positivity)
    _ = _ := by rw [show (2*Real.exp (-t))*(M*Real.exp (2*t))=2*M*(Real.exp (-t)*Real.exp (2*t)) by ring,E]

theorem weighted_positive {M t : ℝ} (hM : 0≤M) (ht : 0≤t) {g : ℝ → ℝ}
    (hg : |g t|≤M*profile t) : TranslationGreen.weight t*|g t|≤2*M := by
  have W := weight_le t
  rw [abs_of_nonneg ht] at W
  have G := hg.trans (mul_le_mul_of_nonneg_left (profile_le_exp_neg t) hM)
  have E : Real.exp t*Real.exp (-t)=1 := by rw [←Real.exp_add];simp
  calc
    _ ≤ (2*Real.exp t)*(M*Real.exp (-t)) :=
      mul_le_mul W G (abs_nonneg _) (by positivity)
    _ = _ := by rw [show (2*Real.exp t)*(M*Real.exp (-t))=2*M*(Real.exp t*Real.exp (-t)) by ring,E,mul_one]

private theorem weighted_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun t => TranslationGreen.weight t*|g t|) := by unfold TranslationGreen.weight;fun_prop

private theorem negative_integral {L T M : ℝ} (hLT : L≤T) (hT : T≤0) (hM : 0≤M)
    {g : ℝ → ℝ} (hg : Continuous g) (hbound : ∀ t ∈ Icc L T, |g t|≤M*profile t) :
    TranslationGreen.size L T g≤2*M := by
  have H : TranslationGreen.size L T g≤∫ t in L..T, 2*M*Real.exp t := by
    apply intervalIntegral.integral_mono_on hLT ((weighted_continuous hg).intervalIntegrable _ _)
      ((continuous_const.mul Real.continuous_exp).intervalIntegrable _ _)
    intro t ht
    exact weighted_negative hM (ht.2.trans hT) (hbound t ht)
  rw [intervalIntegral.integral_const_mul,integral_exp] at H
  have E : Real.exp T≤1 := Real.exp_le_one_iff.mpr hT
  nlinarith [mul_nonneg hM (Real.exp_pos L).le,mul_le_mul_of_nonneg_left E hM]

private theorem positive_integral {L T M : ℝ} (hLT : L≤T) (hL : 0≤L) (hM : 0≤M)
    {g : ℝ → ℝ} (hg : Continuous g) (hbound : ∀ t ∈ Icc L T, |g t|≤M*profile t) :
    TranslationGreen.size L T g≤2*M*(T-L) := by
  have H : TranslationGreen.size L T g≤∫ _ in L..T, (2*M:ℝ) := by
    apply intervalIntegral.integral_mono_on hLT ((weighted_continuous hg).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro t ht
    exact weighted_positive hM (hL.trans ht.1) (hbound t ht)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at H
  nlinarith

/-- Explicit compatibility estimate; the positive log-radius length causes a logarithmic loss. -/
theorem size_bound {L T M : ℝ} (hLT : L≤T) (hM : 0≤M) {g : ℝ → ℝ} (hg : Continuous g)
    (hbound : ∀ t ∈ Icc L T, |g t|≤M*profile t) :
    TranslationGreen.size L T g≤2*(1+max T 0)*M := by
  by_cases hT : T≤0
  · have H := negative_integral hLT hT hM hg hbound
    simpa [max_eq_right hT] using H
  have hT0 : 0≤T := (lt_of_not_ge hT).le
  rw [max_eq_left hT0]
  by_cases hL : 0≤L
  · have H := positive_integral hLT hL hM hg hbound
    nlinarith [mul_nonneg hM hL]
  have hL0 : L≤0 := (lt_of_not_ge hL).le
  have A := negative_integral hL0 le_rfl hM hg (fun t ht => hbound t ⟨ht.1,ht.2.trans hT0⟩)
  have B := positive_integral hT0 le_rfl hM hg (fun t ht => hbound t ⟨hL0.trans ht.1,ht.2⟩)
  have E := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((weighted_continuous hg).intervalIntegrable L 0) ((weighted_continuous hg).intervalIntegrable 0 T)
  change TranslationGreen.size L 0 g+TranslationGreen.size 0 T g=TranslationGreen.size L T g at E
  nlinarith

/-- Ray source in the actual moving and rescaled physical coordinates. -/
def radialSource (δ : ℝ) (ξ : ℂ) (F : ℂ → ℝ) (t : ℝ) :=
  (δ*Real.exp t)^2*F (ξ+(δ:ℂ)*(Real.exp t:ℂ))

theorem physical_source_bound {δ M t : ℝ} (hδ : 0<δ) (ξ : ℂ) (F : ℂ → ℝ)
    (hF : MovingProjection.sourceWeight (δ^2) ξ (ξ+(δ:ℂ)*(Real.exp t:ℂ))*
      |F (ξ+(δ:ℂ)*(Real.exp t:ℂ))|≤M) :
    |radialSource δ ξ F t|≤M*profile t := by
  have W := MovingProjection.sourceWeight_rescaled hδ ξ (Real.exp t:ℂ)
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos t),←exp_two] at W
  rw [W] at hF
  unfold radialSource profile
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (denominator_pos t)).mpr
  have H := mul_le_mul_of_nonneg_left hF (Real.exp_pos (2*t)).le
  rw [exp_two] at H ⊢
  nlinarith

theorem radialSource_continuous {δ : ℝ} (ξ : ℂ) {F : ℂ → ℝ} (hF : Continuous F) :
    Continuous (radialSource δ ξ F) := by unfold radialSource;fun_prop


/-- Integrated physical-to-channel norm bridge on an actual moving radial ray. -/
theorem physical_ray_size_bound {δ L T M : ℝ} (hδ : 0<δ) (hLT : L≤T) (hM : 0≤M)
    (ξ : ℂ) (F : ℂ → ℝ) (hg : Continuous (radialSource δ ξ F))
    (hF : ∀ t ∈ Icc L T, MovingProjection.sourceWeight (δ^2) ξ
      (ξ+(δ:ℂ)*(Real.exp t:ℂ))*|F (ξ+(δ:ℂ)*(Real.exp t:ℂ))|≤M) :
    TranslationGreen.size L T (radialSource δ ξ F)≤2*(1+max T 0)*M :=
  size_bound hLT hM hg (fun t ht => physical_source_bound hδ ξ F (hF t ht))

/-- The constructed projected channel inverse in the physical source norm.
The logarithmic factor is displayed; it is not an endpoint-independent bound. -/
theorem projected_channel_bound {L T t M : ℝ} (hL : L≤-1) (hT : 1≤T)
    (hl : L≤t) (ht : t≤T) (hM : 0≤M) {g : ℝ → ℝ} (hg : Continuous g)
    (hbound : ∀ s ∈ Icc L T, |g s|≤M*profile s) :
    |TranslationCutoff.inverse L T g t|≤
      6*(1+TranslationCutoff.sourceSize/TranslationCutoff.gram)*(1+max T 0)*M := by
  have A := TranslationCutoff.uniform_bound hL hT hl ht hg
  have B := size_bound (show L≤T by linarith) hM hg hbound
  have C : 0≤3*(1+TranslationCutoff.sourceSize/TranslationCutoff.gram) := by
    have := TranslationCutoff.sourceSize_nonneg
    have := TranslationCutoff.gram_pos
    positivity
  exact A.trans ((mul_le_mul_of_nonneg_left B C).trans_eq (by ring))

/-- Full physical disk version, with the essential inner-vanishing condition retained. -/
theorem projected_dipole_bound {a L x y M : ℝ} (ha : 0<a) (hL : L≤-1)
    (hT : 1≤outer a) (hb : radiusSq x y≤1) (hM : 0≤M) {g : ℝ → ℝ}
    (hg : Continuous g) (hvan : ∀ t≤L, g t=0)
    (hbound : ∀ s ∈ Icc L (outer a), |g s|≤M*profile s) :
    |Dipole.projectedLift a L g x y|≤
      6*(1+TranslationCutoff.sourceSize/TranslationCutoff.gram)*(1+max (outer a) 0)*M := by
  have A := Dipole.projected_bound ha hL hT hb hg hvan
  have B := size_bound (show L≤outer a by linarith) hM hg hbound
  have C : 0≤3*(1+TranslationCutoff.sourceSize/TranslationCutoff.gram) := by
    have := TranslationCutoff.sourceSize_nonneg
    have := TranslationCutoff.gram_pos
    positivity
  exact A.trans ((mul_le_mul_of_nonneg_left B C).trans_eq (by ring))

end PDELibNextR7.PhysicalSourceNorm
