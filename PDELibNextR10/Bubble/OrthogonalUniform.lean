import PDELibNextR10.Bubble.OrthogonalBounds
import PDELibNextR10.Bubble.OrthogonalUniqueness

/-!
# A uniform estimate for the actual solution-orthogonal translation inverse

Original private PDELib proofs, 2026. Constants are obtained from the explicit
cutoff, Green kernel and negative response Gram; no inverse estimate is assumed.
This controls the complete augmented inverse of one logarithmic halfline channel
uniformly as its outer endpoint varies above 1. It is not a full domain estimate.
-/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace PDELibNextR10.OrthogonalUniform
open PDELibBubble.Jacobi (prim p)
open PDELibNextR7.TranslationGreen
open PDELibNextR7.TranslationCutoff (source source_continuous gram gram_pos sourceSize sourceSize_nonneg)
open PDELibNextR9.OrthogonalKernel
open PDELibNextR9.OrthogonalInverse (projected coefficient pairing_sub)
open PDELibNextR8.TranslationHalfLine (total sourceWeight center wMoment hMoment)
open PDELibNextR10.OrthogonalBounds
open PDELibNextR10.OrthogonalUniqueness

private theorem weight_continuous : Continuous weight := by unfold weight;fun_prop
private theorem weight_nonneg (t : ℝ) : 0≤weight t := by unfold weight;positivity

private theorem green_source_nonneg (t : ℝ) : 0≤green (-1) source t := by
  by_cases ht : t≤-1
  · have Z (v : ℝ → ℝ) : prim (-1) (v*source) t=0 := by
      unfold prim
      calc
        _ = ∫ _ in (-1:ℝ)..t, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_comm,uIcc_of_le ht] at hs
          simp [PDELibNextR7.TranslationCutoff.source_zero
            (show 1≤|s| from le_trans (by linarith [hs.2]) (neg_le_abs s))]
        _ = 0 := by simp
    simp [green,Z w,Z h]
  · have ht' : (-1:ℝ)≤t := le_of_not_ge ht
    have E : green (-1) source t=
        ∫ s in (-1:ℝ)..t, (h t*w s-w t*h s)*source s := by
      unfold green prim
      rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
      have I1 : IntervalIntegrable (fun s => h t*(w*source) s) volume (-1) t :=
        (continuous_const.mul (cw.mul source_continuous)).intervalIntegrable _ _
      have I2 : IntervalIntegrable (fun s => w t*(h*source) s) volume (-1) t :=
        (continuous_const.mul (ch.mul source_continuous)).intervalIntegrable _ _
      rw [←intervalIntegral.integral_sub I1 I2]
      apply intervalIntegral.integral_congr
      intro s _
      simp only [Pi.mul_apply]
      ring
    rw [E]
    apply intervalIntegral.integral_nonneg ht'
    intro s hs
    have H := ratio_strictMono.monotone hs.2
    unfold ratio at H
    have Q := (div_le_div_iff₀ (w_pos s) (w_pos t)).mp H
    exact mul_nonneg (by nlinarith) (source_nonneg s)

/-- Nonnegative coefficient of the regular homogeneous correction. -/
def beta (T : ℝ) := green (-1) source T/w T

theorem beta_nonneg (T : ℝ) : 0≤beta T := div_nonneg (green_source_nonneg T) (w_pos T).le

theorem response_abs_le {T t : ℝ} (_hT : 1≤T) (ht : t≤T) :
    |response T t|≤beta T := by
  have H : response T t≤0 := by
    by_cases hl : -1≤t
    · exact response_nonpos hl ht
    · have hi := inverse_inner (L:=(-1:ℝ)) T (le_of_not_ge hl)
        (fun s hs => PDELibNextR7.TranslationCutoff.source_zero
          (show 1≤|s| from le_trans (by linarith) (neg_le_abs s)))
      change response T t= -beta T*w t at hi
      rw [hi]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (beta_nonneg T)) (w_pos t).le
  rw [abs_of_nonpos H]
  have B := mul_le_mul_of_nonneg_left (w_le_one t) (beta_nonneg T)
  change -(green (-1) source t-beta T*w t)≤beta T
  linarith [green_source_nonneg t]

/-- Explicit fixed bound for the normalized correction response. -/
def responseConstant : ℝ := beta 1/gap+1/gram

theorem responseConstant_pos : 0<responseConstant :=
  add_pos_of_nonneg_of_pos (div_nonneg (beta_nonneg 1) gap_pos.le) (one_div_pos.mpr gram_pos)

theorem normalized_response_bound {T t : ℝ} (hT : 1≤T) (ht : t≤T) :
    |response T t|/|responseGram T|≤responseConstant := by
  have L : 0≤ratio T-ratio 1 := sub_nonneg.mpr (ratio_strictMono.monotone hT)
  have G : |responseGram T|=gap+(ratio T-ratio 1)*gram^2 := by
    rw [abs_of_neg (responseGram_neg hT),responseGram_difference (by norm_num : (1:ℝ)≤1) hT]
    unfold gap
    ring
  have B : beta T=beta 1+(ratio T-ratio 1)*gram := by
    unfold beta
    rw [trace_quotient hT,trace_quotient (by norm_num : (1:ℝ)≤1)]
    ring
  have P : 0 < |responseGram T| := abs_pos.mpr (responseGram_neg hT).ne
  refine (div_le_div_of_nonneg_right (response_abs_le hT ht) P.le).trans ?_
  rw [B,add_div]
  have A : beta 1/|responseGram T|≤beta 1/gap :=
    div_le_div_of_nonneg_left (beta_nonneg 1) gap_pos (gram_abs_lower hT)
  have C : ((ratio T-ratio 1)*gram)/|responseGram T|≤1/gram := by
    apply (div_le_div_iff₀ P gram_pos).mpr
    rw [G]
    nlinarith [gap_pos]
  exact add_le_add A C

private theorem source_compact : HasCompactSupport source := by
  apply HasCompactSupport.intro (K:=Icc (-1:ℝ) 1) isCompact_Icc
  intro s hs
  apply PDELibNextR7.TranslationCutoff.source_zero
  by_contra H
  have A := abs_lt.mp (lt_of_not_ge H)
  exact hs ⟨by linarith [A.1],A.2.le⟩

theorem sourceWeighted_integrable : Integrable (sourceWeight source) :=
  (weight_continuous.mul source_continuous.abs).integrable_of_hasCompactSupport
    source_compact.abs.mul_left

private theorem source_moment_integrable : Integrable (w*source) :=
  (cw.mul source_continuous).integrable_of_hasCompactSupport source_compact.mul_left

theorem total_source_gram {T : ℝ} (hT : 1≤T) : total T (w*source)=gram := by
  have H : Tendsto (fun L => prim L (w*source) T) atBot (𝓝 gram) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (-1:ℝ)] with L hL
    exact (PDELibNextR7.TranslationCutoff.gram_interval hL hT).symm
  exact tendsto_nhds_unique (PDELibNextR8.TranslationHalfLine.from_left
    source_moment_integrable.integrableOn) H

theorem total_source_size {T : ℝ} (hT : 1≤T) : total T (sourceWeight source)=sourceSize := by
  have H : Tendsto (fun L => prim L (sourceWeight source) T) atBot (𝓝 sourceSize) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (-1:ℝ)] with L hL
    exact (PDELibNextR7.TranslationCutoff.sourceSize_interval hL hT).symm
  exact tendsto_nhds_unique (PDELibNextR8.TranslationHalfLine.from_left
    sourceWeighted_integrable.integrableOn) H

theorem w_moment_bound {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    |total T (w*g)|≤total T (sourceWeight g) := by
  apply le_of_tendsto_of_tendsto
    (PDELibNextR8.TranslationHalfLine.from_left
      (PDELibNextR8.TranslationHalfLine.moment_integrable hg hi).1).abs
    (PDELibNextR8.TranslationHalfLine.from_left hi)
  filter_upwards [eventually_le_atBot T] with L hL
  exact PDELibNextR7.TranslationCutoff.moment_bound hL hg

/-- Actual scalar source correction computed by a convergent improper moment. -/
def sourceCorrection (T : ℝ) (g : ℝ → ℝ) := total T (w*g)/gram

def balancedSource (T : ℝ) (g : ℝ → ℝ) (s : ℝ) := g s-sourceCorrection T g*source s

theorem balancedSource_continuous (T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (balancedSource T g) := hg.sub (continuous_const.mul source_continuous)

theorem sourceCorrection_bound {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    |sourceCorrection T g|≤total T (sourceWeight g)/gram := by
  unfold sourceCorrection
  rw [abs_div,abs_of_pos gram_pos]
  exact div_le_div_of_nonneg_right (w_moment_bound hg hi) gram_pos.le

private theorem balanced_weight_bound (T : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    sourceWeight (balancedSource T g) s≤sourceWeight g s+|sourceCorrection T g| *sourceWeight source s := by
  have H := mul_le_mul_of_nonneg_left (abs_sub (g s) (sourceCorrection T g*source s)) (weight_nonneg s)
  convert H using 1 <;> simp only [balancedSource,sourceWeight,abs_mul];ring

theorem balanced_integrable {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    IntegrableOn (sourceWeight (balancedSource T g)) (Iic T) := by
  apply (hi.add (sourceWeighted_integrable.integrableOn.const_mul |sourceCorrection T g|)).mono'
    (weight_continuous.mul (balancedSource_continuous T hg).abs).aestronglyMeasurable
  refine ae_of_all _ fun s => ?_
  simp only [Real.norm_eq_abs,Pi.mul_apply,Pi.add_apply]
  rw [abs_of_nonneg (mul_nonneg (weight_nonneg s) (abs_nonneg _))]
  exact balanced_weight_bound T g s

theorem balanced_moment_zero {T : ℝ} (hT : 1≤T) {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    total T (w*balancedSource T g)=0 := by
  have E : w*balancedSource T g=fun s => (w*g) s-sourceCorrection T g*(w*source) s := by
    funext s;simp only [Pi.mul_apply,balancedSource];ring
  rw [E,total,integral_sub (PDELibNextR8.TranslationHalfLine.moment_integrable hg hi).1
    (source_moment_integrable.integrableOn.const_mul _),integral_const_mul]
  change total T (w*g)-sourceCorrection T g*total T (w*source)=0
  rw [total_source_gram hT]
  unfold sourceCorrection
  field_simp [gram_pos.ne']
  ring

theorem balanced_size_bound {T : ℝ} (hT : 1≤T) {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    total T (sourceWeight (balancedSource T g))≤(1+sourceSize/gram)*total T (sourceWeight g) := by
  have H : total T (sourceWeight (balancedSource T g))≤
      total T (sourceWeight g)+|sourceCorrection T g| *total T (sourceWeight source) := by
    unfold total
    rw [←integral_const_mul,←integral_add hi (sourceWeighted_integrable.integrableOn.const_mul _)]
    exact integral_mono (balanced_integrable hg hi)
      (hi.add (sourceWeighted_integrable.integrableOn.const_mul _)) (balanced_weight_bound T g)
  rw [total_source_size hT] at H
  have C := mul_le_mul_of_nonneg_right (sourceCorrection_bound hg hi) sourceSize_nonneg
  calc
    _ ≤ total T (sourceWeight g)+|sourceCorrection T g| *sourceSize := H
    _ ≤ total T (sourceWeight g)+(total T (sourceWeight g)/gram)*sourceSize := add_le_add le_rfl C
    _ = _ := by ring

/-- The actual orthogonal solution can be computed from a moment-balanced source.
The identity is obtained by classical endpoint uniqueness, not postulated. -/
theorem balanced_identification {T t : ℝ} (hT : 1≤T) (ht : t≤T)
    {g : ℝ → ℝ} (hg : Continuous g) (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    coefficient T g=sourceCorrection T g+
      pairing (PDELibNextR8.TranslationHalfLine.inverse T (balancedSource T g))/responseGram T ∧
    projected T g t=PDELibNextR8.TranslationHalfLine.inverse T (balancedSource T g) t-
      (pairing (PDELibNextR8.TranslationHalfLine.inverse T (balancedSource T g))/responseGram T)*response T t := by
  let f := balancedSource T g
  let B := PDELibNextR8.TranslationHalfLine.inverse T f
  let d := pairing B/responseGram T
  let v := fun s => B s-d*response T s
  let v' := fun s => inverseSlope T f s-d*responseSlope T s
  have hf : Continuous f := balancedSource_continuous T hg
  have hif : IntegrableOn (sourceWeight f) (Iic T) := balanced_integrable hg hi
  have DB (s : ℝ) : HasDerivAt B (inverseSlope T f s) s :=
    PDELibNextR8.TranslationHalfLine.inverse_deriv T s hf
  have D (s : ℝ) (_hs : s≤T) : HasDerivAt v (v' s) s :=
    (DB s).sub ((response_deriv T s).const_mul d)
  have DD (s : ℝ) (_hs : s≤T) :
      HasDerivAt v' ((1-2*p s)*v s+g s-(sourceCorrection T g+d)*source s) s := by
    convert (PDELibNextR8.TranslationHalfLine.inverse_second_deriv T s hf).sub
      ((response_second_deriv T s).const_mul d) using 1
    · rfl
    · dsimp [v,f,B,balancedSource]
      ring
  have W : Tendsto (wMoment v v') atBot (𝓝 0) := by
    have E : wMoment v v'=fun s => wMoment B (inverseSlope T f) s-
        d*wMoment (response T) (responseSlope T) s := by
      funext s;unfold wMoment;dsimp [v,v'];ring
    rw [E]
    simpa using (inverse_wMoment_limit hf hif).sub ((response_wMoment_limit T).const_mul d)
  have H : Tendsto (hMoment v v') atBot
      (𝓝 (center T f T/w T-d*(green (-1) source T/w T))) := by
    have E : hMoment v v'=fun s => hMoment B (inverseSlope T f) s-
        d*hMoment (response T) (responseSlope T) s := by
      funext s;unfold hMoment;dsimp [v,v'];ring
    rw [E]
    exact (inverse_hMoment_limit hf hif).sub ((response_hMoment_limit T).const_mul d)
  have boundary : v T=0 := by
    simp [v,B,PDELibNextR8.TranslationHalfLine.trace,response,PDELibNextR7.TranslationGreen.trace]
  have orthogonal : pairing v=0 := by
    have CB : Continuous B := continuous_iff_continuousAt.mpr fun s => (DB s).continuousAt
    rw [show v=fun s => B s-d*response T s from rfl,pairing_sub CB (response_continuous T)]
    change pairing B-(pairing B/responseGram T)*responseGram T=0
    field_simp [(responseGram_neg hT).ne]
    ring
  have U := augmented_unique hT hg hi D DD W H boundary orthogonal
  exact ⟨U.1.symm,(U.2 t ht).symm⟩

theorem projected_balanced_formula {T t : ℝ} (hT : 1≤T) (ht : t≤T)
    {g : ℝ → ℝ} (hg : Continuous g) (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    projected T g t=PDELibNextR8.TranslationHalfLine.inverse T (balancedSource T g) t-
      (pairing (PDELibNextR8.TranslationHalfLine.inverse T (balancedSource T g))/responseGram T)*response T t :=
  (balanced_identification hT ht hg hi).2

theorem balanced_inverse_bound {T t : ℝ} (hT : 1≤T) (ht : t≤T)
    {g : ℝ → ℝ} (hg : Continuous g) (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    |PDELibNextR8.TranslationHalfLine.inverse T (balancedSource T g) t|≤
      3*(1+sourceSize/gram)*total T (sourceWeight g) := by
  have A := PDELibNextR8.TranslationHalfLine.uniform_bound ht
    (balancedSource_continuous T hg) (balanced_integrable hg hi) (balanced_moment_zero hT hg hi)
  have C := balanced_size_bound hT hg hi
  nlinarith

/-- Fixed mass of the actual nonnegative cutoff source. -/
def pairingMass : ℝ := prim (-1) source 1

theorem pairingMass_nonneg : 0≤pairingMass :=
  intervalIntegral.integral_nonneg_of_forall (by norm_num) source_nonneg

theorem pairing_bound {v : ℝ → ℝ} (hv : Continuous v) {M : ℝ}
    (H : ∀s∈Icc (-1:ℝ) 1, |v s|≤M) : |pairing v|≤pairingMass*M := by
  unfold pairing pairingMass prim
  calc
    _ ≤ ∫ s in (-1:ℝ)..1, |(source*v) s| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ s in (-1:ℝ)..1, source s*M := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((source_continuous.mul hv).abs.intervalIntegrable _ _)
        ((source_continuous.mul continuous_const).intervalIntegrable _ _)
      intro s hs
      simp only [Pi.mul_apply,abs_mul,abs_of_nonneg (source_nonneg s)]
      exact mul_le_mul_of_nonneg_left (H s hs) (source_nonneg s)
    _ = _ := intervalIntegral.integral_mul_const M source

/-- A fixed, positive constant; all its ingredients are explicit cutoff integrals. -/
def inverseConstant : ℝ := (1+pairingMass*responseConstant)*3*(1+sourceSize/gram)

theorem inverseConstant_pos : 0 < inverseConstant := by
  have H := mul_nonneg pairingMass_nonneg responseConstant_pos.le
  have G := div_nonneg sourceSize_nonneg gram_pos.le
  unfold inverseConstant
  positivity

/-- The complete augmented inverse is uniformly bounded for all outer endpoints
T≥1 and all t≤T. No zero source moment is required. The norm is the actual
convergent exponential weighted L¹ source norm. -/
theorem uniform_bound {T t : ℝ} (hT : 1≤T) (ht : t≤T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    |projected T g t|≤ inverseConstant*total T (sourceWeight g) := by
  let f := balancedSource T g
  let B := PDELibNextR8.TranslationHalfLine.inverse T f
  let M := 3*(1+sourceSize/gram)*total T (sourceWeight g)
  have HB (s : ℝ) (hs : s≤T) : |B s|≤M := balanced_inverse_bound hT hs hg hi
  have CB : Continuous B := continuous_iff_continuousAt.mpr fun s =>
    (PDELibNextR8.TranslationHalfLine.inverse_deriv T s (balancedSource_continuous T hg)).continuousAt
  have P : |pairing B|≤pairingMass*M := pairing_bound CB fun s hs => HB s (hs.2.trans hT)
  have R : |(pairing B/responseGram T)*response T t|≤pairingMass*M*responseConstant := by
    rw [abs_mul,abs_div]
    calc
      _ = |pairing B| *(|response T t|/|responseGram T|) := by ring
      _ ≤ |pairing B| *responseConstant :=
        mul_le_mul_of_nonneg_left (normalized_response_bound hT ht) (abs_nonneg _)
      _ ≤ pairingMass*M*responseConstant := mul_le_mul_of_nonneg_right P responseConstant_pos.le
  rw [projected_balanced_formula hT ht hg hi]
  change |B t-(pairing B/responseGram T)*response T t|≤_
  refine (abs_sub _ _).trans ?_
  calc
    _ ≤ M+pairingMass*M*responseConstant := add_le_add (HB t ht) R
    _ = _ := by dsimp [M,inverseConstant];ring

/-- Fixed bound for the accompanying finite-dimensional forcing multiplier. -/
def multiplierConstant : ℝ := 1/gram+pairingMass*3*(1+sourceSize/gram)/gap

theorem multiplierConstant_pos : 0<multiplierConstant := by
  have H := pairingMass_nonneg
  have G := div_nonneg sourceSize_nonneg gram_pos.le
  unfold multiplierConstant
  exact add_pos_of_pos_of_nonneg (one_div_pos.mpr gram_pos)
    (div_nonneg (by positivity) gap_pos.le)

theorem uniform_multiplier_bound {T : ℝ} (hT : 1≤T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    |coefficient T g|≤multiplierConstant*total T (sourceWeight g) := by
  let B := PDELibNextR8.TranslationHalfLine.inverse T (balancedSource T g)
  let M := 3*(1+sourceSize/gram)*total T (sourceWeight g)
  have CB : Continuous B := continuous_iff_continuousAt.mpr fun s =>
    (PDELibNextR8.TranslationHalfLine.inverse_deriv T s (balancedSource_continuous T hg)).continuousAt
  have P : |pairing B|≤pairingMass*M := pairing_bound CB fun s hs =>
    balanced_inverse_bound hT (hs.2.trans hT) hg hi
  have D : |pairing B/responseGram T|≤pairingMass*M/gap := by
    rw [abs_div]
    calc
      _ ≤ |pairing B|/gap :=
        div_le_div_of_nonneg_left (abs_nonneg _) gap_pos (gram_abs_lower hT)
      _ ≤ pairingMass*M/gap := div_le_div_of_nonneg_right P gap_pos.le
  rw [(balanced_identification hT (le_refl T) hg hi).1]
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ total T (sourceWeight g)/gram+pairingMass*M/gap :=
      add_le_add (sourceCorrection_bound hg hi) D
    _ = _ := by dsimp [M,multiplierConstant];ring

end PDELibNextR10.OrthogonalUniform
