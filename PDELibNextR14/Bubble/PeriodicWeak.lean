import PDELibNextR14.Bubble.PeriodicCutoff
import PDELibNextR14.Bubble.PeriodicCancellation
import PDELibNextR12.Bubble.PeriodicModes
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# One-period weak equation for the actual high Green field

Original private PDELib R14 proofs by OpenAI Codex, 2026. The two angular
cutoff errors cancel by the constructed partition and genuine integration.
The field and forcing remain the inherited actual Fourier Green series and
original physical source. This file does not assert center removability or a
complete noncircular-domain inverse. Inherited authorship/private scope retained.
-/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace PDELibNextR14.PeriodicWeak
open PDELibNextR14.PeriodicCutoff
open PDELibNextR13 PolarDifferential PolarSupport AngularPhysical
open PDELibNextR12 GeneralWeakTest
open PDELibNextR11 HighWeakSeries HighWeakTensor PhysicalWeakSource
open PDELibNextR10.HighHalfSeries
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR9.LocalHighMode (coefficients coefficients_continuous coefficient_bound)

/-- Differentiation preserves actual real periodicity. -/
theorem deriv_periodic {F : ℝ → ℝ} {L : ℝ} (h : Function.Periodic F L) :
    Function.Periodic (deriv F) L := by
  intro θ
  have E : (fun x => F (x+L))=F := funext h
  have H := congrArg (fun f => deriv f θ) E
  simpa only [deriv_comp_add_const] using H

theorem first_pullback_periodic {δ : ℝ} (ξ : ℂ) {f : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (t : ℝ) :
    Function.Periodic (fun θ => first false (pullback δ ξ f) (t,θ)) (2*Real.pi) := by
  have E : (fun θ => first false (pullback δ ξ f) (t,θ))=
      deriv (fun θ => pullback δ ξ f (t,θ)) := by
    funext θ
    exact (first_false ((pullback_contDiff δ ξ hf).differentiable (by norm_num)) t θ).symm
  rw [E]
  exact deriv_periodic (pullback_periodic δ ξ f t)

theorem test_pullback_periodic {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) {f : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (t : ℝ) :
    Function.Periodic (fun θ => test (pullback δ ξ f) (t,θ)) (2*Real.pi) := by
  intro θ
  simp only [physical_adjoint_pullback hδ ξ hf,point_periodic δ ξ t θ]

theorem highSource_periodic (δ : ℝ) (ξ : ℂ) (F : ℂ → ℝ) (t : ℝ) :
    Function.Periodic (highSource δ ξ F t) (2*Real.pi) := by
  intro θ
  have E := point_periodic δ ξ t θ
  simp only [point_eq_circlePoint] at E
  simp only [highSource,E,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem source_angular_continuous (δ : ℝ) (ξ : ℂ) (F : C(ℂ,ℝ)) (t : ℝ) :
    Continuous (highSource δ ξ F t) := by
  unfold highSource circlePoint
  fun_prop

/-- The three actual angular weights have the required real-line integrals. -/
theorem angular_fold {V A B C : ℝ → ℝ}
    (hV : Continuous V) (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (pV : Function.Periodic V (2*Real.pi)) (pA : Function.Periodic A (2*Real.pi))
    (pB : Function.Periodic B (2*Real.pi)) (pC : Function.Periodic C (2*Real.pi)) :
    (∫θ : ℝ, V θ*(cutoff θ*A θ+2*deriv cutoff θ*B θ+deriv (deriv cutoff) θ*C θ))=
      ∫θ in Ioo (-Real.pi) Real.pi, V θ*A θ := by
  have A0 := PeriodicCancellation.cutoff_integral (hV.mul hA) (pV.mul pA)
  have A1 := PeriodicCancellation.first_integral (hV.mul hB) (pV.mul pB)
  have A2 := PeriodicCancellation.second_integral (hV.mul hC) (pV.mul pC)
  have I0 := PeriodicCancellation.cutoff_integrable (hV.mul hA)
  have I1 := PeriodicCancellation.first_integrable (hV.mul hB)
  have I2 := PeriodicCancellation.second_integrable (hV.mul hC)
  simp only [Pi.mul_apply] at A0 A1 A2 I0 I1 I2
  have J : (∫θ : ℝ, (cutoff θ*(V θ*A θ)+2*(deriv cutoff θ*(V θ*B θ)))+
        deriv (deriv cutoff) θ*(V θ*C θ))=
      (∫θ : ℝ,cutoff θ*(V θ*A θ)+2*(deriv cutoff θ*(V θ*B θ)))+
        ∫θ : ℝ,deriv (deriv cutoff) θ*(V θ*C θ) := integral_add (I0.add (I1.const_mul 2)) I2
  have K : (∫θ : ℝ,cutoff θ*(V θ*A θ)+2*(deriv cutoff θ*(V θ*B θ)))=
      (∫θ : ℝ,cutoff θ*(V θ*A θ))+(∫θ : ℝ,2*(deriv cutoff θ*(V θ*B θ))) :=
    integral_add I0 (I1.const_mul 2)
  calc
    _ = ∫θ : ℝ, (cutoff θ*(V θ*A θ)+2*(deriv cutoff θ*(V θ*B θ)))+
        deriv (deriv cutoff) θ*(V θ*C θ) := by apply integral_congr_ae;filter_upwards [] with θ;ring
    _ = _ := by rw [J,K,integral_const_mul,A0,A1,A2];ring

/-- Physical support gives the radial support of the uncut periodic pullback. -/
theorem pullback_cylinder {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (f : ℂ → ℝ)
    (hf : tsupport f ⊆ Metric.closedBall ξ (δ*Real.exp T)) :
    tsupport (pullback δ ξ f) ⊆ cylinder T := by
  intro z hz
  have K := hf (tsupport_comp_subset_preimage f (point_contDiff δ ξ (n:=0)).continuous hz)
  simp only [Metric.mem_closedBall,dist_eq_norm] at K
  rw [point_distance hδ] at K
  exact Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hδ).mp K)


/-- True angular continuity of the full actual Green field at every allowed radius. -/
theorem field_angular_continuous (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) :
    Continuous (fun θ =>
      series T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) (t,θ)+
      series T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) (t,θ)) := by
  have H (b : Bool) := series_continuousOn (T:=T) (M:=2*‖S‖) (by positivity)
    (coefficients_continuous D hδ ξ S hball
      (fun k => (HighWeakTensor.angular_contDiff b ((k:ℝ)+2)).continuous))
    (fun k u hu => coefficient_bound D hδ ξ S hball hr hu (angularFamily b k)
      (fun θ _ => angular_bound b ((k:ℝ)+2) θ))
    (fun k θ => angular_bound b ((k:ℝ)+2) θ)
    (fun k => (HighWeakTensor.angular_contDiff b ((k:ℝ)+2)).continuous)
  exact ((H true).comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ht)).add
    ((H false).comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ht))

set_option maxHeartbeats 800000 in
/-- One full angular period of the actual source/Green weak equation. The
physical test avoids the center; the two angular-cutoff error integrals have
been proved zero. No additional periodic weak equation is a hypothesis. -/
theorem physical_high_period (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hsf : HasCompactSupport f) (hξ : ξ∉tsupport f)
    (hfdisk : tsupport f ⊆ Metric.closedBall ξ (δ*Real.exp T)) :
    (∫t : ℝ, ∫θ in Ioo (-Real.pi) Real.pi,
      (series T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) (t,θ)+
       series T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) (t,θ))*
        test (pullback δ ξ f) (t,θ))=
    (∫t : ℝ, ∫θ in Ioo (-Real.pi) Real.pi,
       highSource δ ξ (physicalData D (δ^2) ξ S) t θ*pullback δ ξ f (t,θ)) := by
  let V : ℝ × ℝ → ℝ := fun z =>
    series T (coefficients D hδ ξ S hball (angularFamily true)) (angularFamily true) z+
    series T (coefficients D hδ ξ S hball (angularFamily false)) (angularFamily false) z
  let Φ := pullback δ ξ f
  have hΦ : ContDiff ℝ 2 Φ := pullback_contDiff δ ξ hf
  have pV (t : ℝ) : Function.Periodic (fun θ => V (t,θ)) (2*Real.pi) :=
    (PeriodicModes.series_periodic true T t _).add (PeriodicModes.series_periodic false T t _)
  have L (t : ℝ) : (∫θ : ℝ,V (t,θ)*physicalCutoff δ ξ f cutoff (t,θ))=
      ∫θ in Ioo (-Real.pi) Real.pi,V (t,θ)*test Φ (t,θ) := by
    have E (θ : ℝ) : physicalCutoff δ ξ f cutoff (t,θ)=
        cutoff θ*test Φ (t,θ)+2*deriv cutoff θ*first false Φ (t,θ)+
          deriv (deriv cutoff) θ*Φ (t,θ) := by
      rw [physicalCutoff_eq hδ ξ hf cutoff_contDiff]
      exact test_cutoff hΦ cutoff_contDiff t θ
    simp_rw [E]
    by_cases ht : t≤T
    · exact angular_fold (field_angular_continuous D hδ ξ S hball hr ht)
        ((test_continuous hΦ).comp (continuous_const.prodMk continuous_id))
        (((first_contDiff false hΦ (m:=1) (by norm_num)).continuous).comp
          (continuous_const.prodMk continuous_id))
        (hΦ.continuous.comp (continuous_const.prodMk continuous_id))
        (pV t) (test_pullback_periodic hδ ξ hf t) (first_pullback_periodic ξ hf t)
        (pullback_periodic δ ξ f t)
    · have hn (θ : ℝ) : (t,θ)∉tsupport Φ := fun hz => ht (pullback_cylinder hδ ξ f hfdisk hz)
      have Z0 (θ : ℝ) := image_eq_zero_of_notMem_tsupport (hn θ)
      have Z1 (θ : ℝ) := image_eq_zero_of_notMem_tsupport
        (fun hz => hn θ (first_tsupport_subset false Φ hz))
      have Z2 (θ : ℝ) := image_eq_zero_of_notMem_tsupport
        (fun hz => hn θ (test_tsupport_subset Φ hz))
      simp only [Z0,Z1,Z2,mul_zero,add_zero,integral_zero]
  have R (t : ℝ) : (∫θ : ℝ,highSource δ ξ (physicalData D (δ^2) ξ S) t θ*
      (cutoff θ*f (point δ ξ t θ)))=
      ∫θ in Ioo (-Real.pi) Real.pi,highSource δ ξ (physicalData D (δ^2) ξ S) t θ*Φ (t,θ) := by
    by_cases ht : t≤T
    · have HC : Continuous (highSource δ ξ (physicalData D (δ^2) ξ S) t) := by
        have HH := source_angular_continuous δ ξ
          (extension D (sq_pos_of_pos hδ) ξ S hball) t
        apply HH.congr
        intro θ
        exact PhysicalWeakTensor.highSource_agrees D hδ ξ S hball hr ht θ
      have HH := PeriodicCancellation.cutoff_integral
        (HC.mul (hΦ.continuous.comp (continuous_const.prodMk continuous_id)))
        ((highSource_periodic δ ξ (physicalData D (δ^2) ξ S) t).mul (pullback_periodic δ ξ f t))
      convert HH using 1
      · apply integral_congr_ae
        filter_upwards [] with θ
        dsimp [Φ,pullback]
        ring
      · rfl
    · have Z (θ : ℝ) : Φ (t,θ)=0 := image_eq_zero_of_notMem_tsupport
        (fun hz => ht (pullback_cylinder hδ ξ f hfdisk hz))
      change (∫θ : ℝ,highSource δ ξ (physicalData D (δ^2) ξ S) t θ*(cutoff θ*Φ (t,θ)))=_
      simp only [Z,mul_zero,integral_zero]
  have LI := physical_cutoff_inverse_integrable D hδ ξ S hball hr hf cutoff_contDiff
    hsf hξ cutoff_compact hfdisk
  have RI := physical_cutoff_source_integrable D hδ ξ S hball hr hf.continuous
    cutoff_contDiff.continuous hsf hξ cutoff_compact hfdisk
  have W := physical_cutoff_weak D hδ ξ S hball hr hf cutoff_contDiff hsf hξ cutoff_compact hfdisk
  rw [integral_prod _ LI,integral_prod _ RI] at W
  change (∫t : ℝ, ∫θ : ℝ,V (t,θ)*physicalCutoff δ ξ f cutoff (t,θ))=_ at W
  simp_rw [L,R] at W
  exact W

end PDELibNextR14.PeriodicWeak
