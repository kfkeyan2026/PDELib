import PDELibNextR9.Bubble.OrthogonalInverse
import PDELibNextR8.Bubble.TranslationHalfLineUniqueness

/-!
# Uniqueness in the actual augmented translation boundary problem

Original private PDELib proofs, 2026. R7/R8/R9 supply the actual Green formula,
Wronskian classification and cutoff response. We prove the constructed solution
has the required regular Wronskian limits and identify every classical augmented
solution with these endpoint conditions, zero outer trace and solution moment.
The hypotheses concern actual derivatives and endpoint behavior, not an assumed
inverse identity. This remains a single logarithmic halfline channel.
-/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace PDELibNextR10.OrthogonalUniqueness
open PDELibBubble.Jacobi (prim p)
open PDELibNextR7.TranslationGreen
open PDELibNextR7.TranslationCutoff (source source_continuous)
open PDELibNextR9.OrthogonalKernel
open PDELibNextR9.OrthogonalInverse (projected projectedSlope coefficient)
open PDELibNextR8.TranslationHalfLine (total sourceWeight center wMoment hMoment)

/-- First derivative of the actual improper Green inverse. -/
def inverseSlope (T : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  slope T g t+dh t*total T (w*g)-dw t*total T (h*g)-(center T g T/w T)*dw t

def responseSlope (T t : ℝ) := slope (-1) source t-(green (-1) source T/w T)*dw t

theorem response_deriv (T t : ℝ) : HasDerivAt (response T) (responseSlope T t) t :=
  inverse_deriv (-1) T t source_continuous

theorem response_second_deriv (T t : ℝ) :
    HasDerivAt (responseSlope T) ((1-2*p t)*response T t+source t) t :=
  inverse_second_deriv (-1) T t source_continuous

theorem inverse_wMoment {T t : ℝ} (ht : t≤T) {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    wMoment (PDELibNextR8.TranslationHalfLine.inverse T g) (inverseSlope T g) t=total t (w*g) := by
  rw [PDELibNextR8.TranslationHalfLine.split ht (cw.mul hg)
    (PDELibNextR8.TranslationHalfLine.moment_integrable hg hi).1]
  unfold wMoment inverseSlope PDELibNextR8.TranslationHalfLine.inverse PDELibNextR8.TranslationHalfLine.center green PDELibNextR7.TranslationGreen.slope
  linear_combination (prim T (w*g) t+total T (w*g))*wronskian t

theorem inverse_hMoment {T t : ℝ} (ht : t≤T) {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    hMoment (PDELibNextR8.TranslationHalfLine.inverse T g) (inverseSlope T g) t=
      total t (h*g)+center T g T/w T := by
  rw [PDELibNextR8.TranslationHalfLine.split ht (ch.mul hg)
    (PDELibNextR8.TranslationHalfLine.moment_integrable hg hi).2]
  unfold hMoment inverseSlope PDELibNextR8.TranslationHalfLine.inverse PDELibNextR8.TranslationHalfLine.center green PDELibNextR7.TranslationGreen.slope
  linear_combination (prim T (h*g) t+total T (h*g)+
    (h T*prim T (w*g) T-w T*prim T (h*g) T+h T*total T (w*g)-w T*total T (h*g))/w T)*wronskian t

theorem inverse_wMoment_limit {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    Tendsto (wMoment (PDELibNextR8.TranslationHalfLine.inverse T g) (inverseSlope T g)) atBot (𝓝 0) := by
  have H : Tendsto (fun t => total t (w*g)) atBot (𝓝 0) := tendsto_integral_Iic_zero tendsto_id
  apply H.congr'
  filter_upwards [eventually_le_atBot T] with t ht
  exact (inverse_wMoment ht hg hi).symm

theorem inverse_hMoment_limit {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    Tendsto (hMoment (PDELibNextR8.TranslationHalfLine.inverse T g) (inverseSlope T g))
      atBot (𝓝 (center T g T/w T)) := by
  have H : Tendsto (fun t => total t (h*g)+center T g T/w T) atBot (𝓝 (center T g T/w T)) := by
    simpa [total] using (tendsto_integral_Iic_zero (f:=h*g) (μ:=volume) tendsto_id).add_const (center T g T/w T)
  apply H.congr'
  filter_upwards [eventually_le_atBot T] with t ht
  exact (inverse_hMoment ht hg hi).symm

private theorem prim_inner_zero (v : ℝ → ℝ) {t : ℝ} (ht : t≤-1) :
    prim (-1) (v*source) t=0 := by
  unfold prim
  calc
    _ = ∫ _ in (-1:ℝ)..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_comm,uIcc_of_le ht] at hs
      simp [PDELibNextR7.TranslationCutoff.source_zero
        (show 1≤|s| from le_trans (by linarith [hs.2]) (neg_le_abs s))]
    _ = 0 := by simp

theorem response_wMoment_limit (T : ℝ) :
    Tendsto (wMoment (response T) (responseSlope T)) atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot (-1:ℝ)] with t ht
  unfold wMoment response responseSlope PDELibNextR7.TranslationGreen.inverse green PDELibNextR7.TranslationGreen.slope
  rw [prim_inner_zero w ht,prim_inner_zero h ht]
  ring

theorem response_hMoment_limit (T : ℝ) :
    Tendsto (hMoment (response T) (responseSlope T)) atBot (𝓝 (green (-1) source T/w T)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot (-1:ℝ)] with t ht
  unfold hMoment response responseSlope PDELibNextR7.TranslationGreen.inverse
  rw [show green (-1) source t=0 by simp [green,prim_inner_zero w ht,prim_inner_zero h ht],
    show slope (-1) source t=0 by simp [PDELibNextR7.TranslationGreen.slope,prim_inner_zero w ht,prim_inner_zero h ht]]
  linear_combination -(green (-1) source T/w T)*wronskian t

private theorem wMoment_sub (u u' v v' : ℝ → ℝ) (c t : ℝ) :
    wMoment (fun s => u s-c*v s) (fun s => u' s-c*v' s) t=
      wMoment u u' t-c*wMoment v v' t := by unfold wMoment;ring

private theorem hMoment_sub (u u' v v' : ℝ → ℝ) (c t : ℝ) :
    hMoment (fun s => u s-c*v s) (fun s => u' s-c*v' s) t=
      hMoment u u' t-c*hMoment v v' t := by unfold hMoment;ring

/-- The actual constructed augmented solution has the regular Wronskian data. -/
theorem projected_wMoment_limit {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    Tendsto (wMoment (projected T g) (projectedSlope T g)) atBot (𝓝 0) := by
  have E : wMoment (projected T g) (projectedSlope T g)=fun t =>
      wMoment (PDELibNextR8.TranslationHalfLine.inverse T g) (inverseSlope T g) t-
        coefficient T g*wMoment (response T) (responseSlope T) t := by
    funext t
    exact wMoment_sub _ _ _ _ _ t
  rw [E]
  simpa using (inverse_wMoment_limit hg hi).sub ((response_wMoment_limit T).const_mul (coefficient T g))

theorem projected_hMoment_limit {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hi : IntegrableOn (sourceWeight g) (Iic T)) :
    Tendsto (hMoment (projected T g) (projectedSlope T g)) atBot
      (𝓝 (center T g T/w T-coefficient T g*(green (-1) source T/w T))) := by
  have E : hMoment (projected T g) (projectedSlope T g)=fun t =>
      hMoment (PDELibNextR8.TranslationHalfLine.inverse T g) (inverseSlope T g) t-
        coefficient T g*hMoment (response T) (responseSlope T) t := by
    funext t
    exact hMoment_sub _ _ _ _ _ t
  rw [E]
  exact (inverse_hMoment_limit hg hi).sub ((response_hMoment_limit T).const_mul (coefficient T g))

/-- Full identification in the stated classical endpoint class: both the
multiplier and the entire solution on the halfline are uniquely determined. -/
theorem augmented_unique {T c b : ℝ} (hT : 1≤T) {g v v' : ℝ → ℝ}
    (hg : Continuous g) (hi : IntegrableOn (sourceWeight g) (Iic T))
    (D : ∀ s≤T, HasDerivAt v (v' s) s)
    (DD : ∀ s≤T, HasDerivAt v' ((1-2*p s)*v s+g s-c*source s) s)
    (W : Tendsto (wMoment v v') atBot (𝓝 0))
    (H : Tendsto (hMoment v v') atBot (𝓝 b))
    (boundary : v T=0) (orthogonal : pairing v=0) :
    c=coefficient T g ∧ ∀t≤T, v t=projected T g t := by
  let u := fun s => v s+c*response T s
  let u' := fun s => v' s+c*responseSlope T s
  have DU (s : ℝ) (hs : s≤T) : HasDerivAt u (u' s) s :=
    (D s hs).add ((response_deriv T s).const_mul c)
  have DDU (s : ℝ) (hs : s≤T) : HasDerivAt u' ((1-2*p s)*u s+g s) s := by
    convert (DD s hs).add ((response_second_deriv T s).const_mul c) using 1
    dsimp [u]
    ring
  have WU : Tendsto (wMoment u u') atBot (𝓝 0) := by
    have E : wMoment u u'=fun t => wMoment v v' t+c*wMoment (response T) (responseSlope T) t := by
      funext t;unfold wMoment;dsimp [u,u'];ring
    rw [E]
    simpa using W.add ((response_wMoment_limit T).const_mul c)
  have HU : Tendsto (hMoment u u') atBot (𝓝 (b+c*(green (-1) source T/w T))) := by
    have E : hMoment u u'=fun t => hMoment v v' t+c*hMoment (response T) (responseSlope T) t := by
      funext t;unfold hMoment;dsimp [u,u'];ring
    rw [E]
    exact H.add ((response_hMoment_limit T).const_mul c)
  have UB : u T=0 := by simp [u,boundary,response,PDELibNextR7.TranslationGreen.trace]
  have E (t : ℝ) (ht : t≤T) : PDELibNextR8.TranslationHalfLine.inverse T g t=v t+c*response T t :=
    PDELibNextR8.TranslationHalfLine.inverse_eq_of_wronskian_limits ht hg hi DU DDU WU HU UB
  have HV : ContinuousOn v (Icc (-1:ℝ) 1) := fun s hs =>
    (D s (hs.2.trans hT)).continuousAt.continuousWithinAt
  have IV : IntervalIntegrable (fun t => source t*v t) volume (-1) 1 :=
    (source_continuous.continuousOn.mul HV).intervalIntegrable_of_Icc (by norm_num : (-1:ℝ)≤1)
  have IR : IntervalIntegrable (fun t => c*(source t*response T t)) volume (-1) 1 :=
    (continuous_const.mul (source_continuous.mul (response_continuous T))).intervalIntegrable (-1) 1
  have P : pairing (PDELibNextR8.TranslationHalfLine.inverse T g)=pairing v+c*responseGram T := by
    unfold pairing responseGram prim
    calc
      _ = ∫ t in (-1:ℝ)..1, source t*v t+c*(source t*response T t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at ht
        simp only [Pi.mul_apply,E t (ht.2.trans hT)]
        ring
      _ = _ := by rw [intervalIntegral.integral_add IV IR,intervalIntegral.integral_const_mul];rfl
  have C : c=coefficient T g := by
    unfold coefficient
    apply (eq_div_iff (responseGram_neg hT).ne).mpr
    rw [orthogonal,zero_add] at P
    exact P.symm
  refine ⟨C,fun t ht => ?_⟩
  unfold projected
  rw [E t ht,←C]
  ring

end PDELibNextR10.OrthogonalUniqueness
