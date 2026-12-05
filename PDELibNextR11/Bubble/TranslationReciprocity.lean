import PDELibNextR10.Bubble.OrthogonalUniform
import PDELibNextR8.Bubble.FourierHalfLine

/-!
# Reciprocity and a physical-norm bound for the actual translation multiplier

Original private PDELib proofs, 2026. The actual half-line Green solutions and
cutoff response are reused with their recorded provenance. Lagrange's identity
is integrated with proved Wronskian endpoint limits. The resulting reciprocal
formula controls the multiplier in unweighted L1, avoiding the older exponential
moment's outer logarithmic loss. No unknown inverse estimate is assumed.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR11.TranslationReciprocity
open PDELibBubble.Jacobi (prim p)
open PDELibNextR7.TranslationGreen
open PDELibNextR7.TranslationCutoff (source source_continuous)
open PDELibNextR8.TranslationHalfLine (total sourceWeight wMoment hMoment)
open PDELibNextR9.OrthogonalKernel
open PDELibNextR9.OrthogonalInverse (coefficient)
open PDELibNextR10.OrthogonalUniqueness
open PDELibNextR10.OrthogonalUniform

private theorem weight_one (s : ℝ) : 1≤weight s := by
  unfold weight
  have H := Real.add_one_le_exp |s|
  linarith [abs_nonneg s]

/-- The earlier explicit absolute moment in particular implies real L1 data. -/
theorem source_integrable {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) : IntegrableOn g (Iic T) := by
  apply hi.mono' hg.aestronglyMeasurable
  exact ae_of_all _ fun s => by
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (weight_one s)

private theorem source_support (v : ℝ → ℝ) :
    Function.support (source*v) ⊆ Ioc (-1:ℝ) 1 := by
  intro s hs
  by_contra H
  have A : 1≤|s| := by
    simp only [mem_Ioc,not_and_or,not_lt,not_le] at H
    rcases H with H|H
    · exact le_trans (by linarith : 1≤-s) (neg_le_abs s)
    · exact le_trans (by linarith : 1≤s) (le_abs_self s)
  exact hs (by simp [PDELibNextR7.TranslationCutoff.source_zero A])

theorem pairing_interval {L T : ℝ} (hL : L≤-1) (hT : 1≤T) (v : ℝ → ℝ) :
    prim L (source*v) T=pairing v := by
  unfold pairing prim
  rw [intervalIntegral.integral_eq_integral_of_support_subset (source_support v)]
  apply intervalIntegral.integral_eq_integral_of_support_subset
  exact (source_support v).trans (fun _ hs => ⟨lt_of_le_of_lt hL hs.1,hs.2.trans hT⟩)

private theorem compact_source_product {v : ℝ → ℝ} (hv : Continuous v) :
    Integrable (source*v) := by
  apply (source_continuous.mul hv).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K:=Icc (-1:ℝ) 1) isCompact_Icc
  intro s hs
  by_contra H
  exact hs ⟨((source_support v) H).1.le,((source_support v) H).2⟩

theorem pairing_total {T : ℝ} (hT : 1≤T) {v : ℝ → ℝ} (hv : Continuous v) :
    total T (source*v)=pairing v := by
  have H : Tendsto (fun L => prim L (source*v) T) atBot (𝓝 (pairing v)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (-1:ℝ)] with L hL
    exact (pairing_interval hL hT v).symm
  exact tendsto_nhds_unique
    (PDELibNextR8.TranslationHalfLine.from_left (compact_source_product hv).integrableOn) H

/-- The actual Lagrange concomitant of the two constructed Green solutions. -/
def concomitant (T : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  response T t*inverseSlope T g t-
    responseSlope T t*PDELibNextR8.TranslationHalfLine.inverse T g t

theorem concomitant_deriv (T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (concomitant T g)
      (response T t*g t-source t*PDELibNextR8.TranslationHalfLine.inverse T g t) t := by
  convert ((response_deriv T t).mul
    (PDELibNextR8.TranslationHalfLine.inverse_second_deriv T t hg)).sub
    ((response_second_deriv T t).mul
      (PDELibNextR8.TranslationHalfLine.inverse_deriv T t hg)) using 1
  · rfl
  · ring

private theorem concomitant_moments (T t : ℝ) (g : ℝ → ℝ) :
    concomitant T g t=
      wMoment (response T) (responseSlope T) t *
        hMoment (PDELibNextR8.TranslationHalfLine.inverse T g) (inverseSlope T g) t-
      hMoment (response T) (responseSlope T) t *
        wMoment (PDELibNextR8.TranslationHalfLine.inverse T g) (inverseSlope T g) t := by
  unfold concomitant wMoment hMoment
  linear_combination
    -(response T t*inverseSlope T g t-responseSlope T t*PDELibNextR8.TranslationHalfLine.inverse T g t)*wronskian t

theorem concomitant_inner_limit {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    Tendsto (concomitant T g) atBot (𝓝 0) := by
  have H := ((response_wMoment_limit T).mul (inverse_hMoment_limit hg hi)).sub
    ((response_hMoment_limit T).mul (inverse_wMoment_limit hg hi))
  have E : concomitant T g = _ := funext fun t => concomitant_moments T t g
  rw [E]
  simpa only [zero_mul,mul_zero,sub_self] using H

theorem concomitant_outer (T : ℝ) (g : ℝ → ℝ) : concomitant T g T=0 := by
  simp [concomitant,response,PDELibNextR7.TranslationGreen.trace,
    PDELibNextR8.TranslationHalfLine.trace]

theorem response_mul_integrable {T : ℝ} (hT : 1≤T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    IntegrableOn ((response T)*g) (Iic T) := by
  apply ((source_integrable hg hi).abs.const_mul (beta T)).mono'
    ((response_continuous T).mul hg).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
  simp only [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right (response_abs_le hT hs) (abs_nonneg _)

/-- Reciprocal pairing of the ACTUAL halfline inverse, including the improper
endpoint. Neither kernel symmetry nor disappearance of boundary terms is assumed. -/
theorem green_reciprocity {T : ℝ} (hT : 1≤T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    pairing (PDELibNextR8.TranslationHalfLine.inverse T g)=total T ((response T)*g) := by
  have C : Continuous (PDELibNextR8.TranslationHalfLine.inverse T g) :=
    continuous_iff_continuousAt.mpr fun t =>
      (PDELibNextR8.TranslationHalfLine.inverse_deriv T t hg).continuousAt
  let f := fun t => response T t*g t-source t*PDELibNextR8.TranslationHalfLine.inverse T g t
  have cf : Continuous f := ((response_continuous T).mul hg).sub (source_continuous.mul C)
  have fi : IntegrableOn f (Iic T) :=
    (response_mul_integrable hT hg hi).sub (compact_source_product C).integrableOn
  have H : Tendsto (fun L => prim L f T) atBot (𝓝 0) := by
    have A := (tendsto_const_nhds (x:=concomitant T g T)).sub (concomitant_inner_limit hg hi)
    rw [concomitant_outer] at A
    simp only [sub_zero] at A
    apply A.congr'
    exact Eventually.of_forall fun L => by
      simpa only [concomitant_outer,prim,f] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => concomitant_deriv T t hg) (cf.intervalIntegrable L T)).symm
  have Z := tendsto_nhds_unique (PDELibNextR8.TranslationHalfLine.from_left fi) H
  change (∫ s in Iic T, ((response T)*g) s-(source*PDELibNextR8.TranslationHalfLine.inverse T g) s)=0 at Z
  rw [integral_sub (response_mul_integrable hT hg hi) (compact_source_product C).integrableOn] at Z
  change total T ((response T)*g)-total T (source*PDELibNextR8.TranslationHalfLine.inverse T g)=0 at Z
  rw [pairing_total hT C] at Z
  linarith

/-- True L1 multiplier control, uniform for every outer endpoint T≥1. -/
theorem multiplier_l1_bound {T : ℝ} (hT : 1≤T) {g : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    |coefficient T g|≤responseConstant*total T (fun t => |g t|) := by
  have P := (responseGram_neg hT).ne
  have I := response_mul_integrable hT hg hi
  unfold coefficient
  rw [green_reciprocity hT hg hi,abs_div]
  have B : |total T ((response T)*g)|≤
      (responseConstant*|responseGram T|)*total T (fun t => |g t|) := by
    unfold total
    calc
      _ ≤ ∫ t in Iic T, |((response T)*g) t| := abs_integral_le_integral_abs
      _ ≤ ∫ t in Iic T, (responseConstant*|responseGram T|)*|g t| := by
        apply integral_mono_ae I.abs ((source_integrable hg hi).abs.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
        simp only [Pi.mul_apply,abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((div_le_iff₀ (abs_pos.mpr P)).mp (normalized_response_bound hT ht)) (abs_nonneg _)
      _ = _ := integral_const_mul _ _
  have D := div_le_div_of_nonneg_right B (abs_nonneg (responseGram T))
  exact D.trans_eq (by field_simp [P])

end PDELibNextR11.TranslationReciprocity
