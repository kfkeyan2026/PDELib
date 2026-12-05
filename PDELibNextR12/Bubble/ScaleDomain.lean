import PDELibNextR12.Bubble.ScaleProfile
import PDELibNextR12.Bubble.ScaleInner

/-!
# Actual domain source mean to the constructed radial scale channel

Original private PDELib R12 proofs, 2026. The mean is a0/2, with a0 computed
using the existing 1/π Fourier convention. Bounds, equation, outer trace and
finite inner trace all use the actual WeightedSource on the contained physical
circles. The rank-one correction acts on the SOURCE; no solution-space moment
or full general-domain inverse is claimed. Inherited provenance is retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR12.ScaleDomain
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR7.PhysicalSourceNorm (profile)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibBubble.Jacobi (p z)

def meanData (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (t : ℝ) :=
  angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) (fun _ => 1) t/2

theorem mean_continuous (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) :
    Continuous (meanData D hδ ξ S hball) :=
  (angularSource_continuous δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball).continuous
    continuous_const).div_const 2

theorem mean_agrees (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) :
    meanData D hδ ξ S hball t=
      angularSource δ ξ (physicalData D (δ^2) ξ S) (fun _ => 1) t/2 := by
  unfold meanData
  rw [angular_agrees D hδ ξ S hball hr ht]

/-- Exact ordinary angular average, including the zero-mode factor one-half. -/
theorem mean_integral (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) :
    meanData D hδ ξ S hball t=
      (1/(2*Real.pi))*∫θ in (0:ℝ)..2*Real.pi,
        (δ*Real.exp t)^2*physicalData D (δ^2) ξ S (circlePoint δ ξ t θ) := by
  rw [mean_agrees D hδ ξ S hball hr ht]
  unfold angularSource
  simp only [mul_one]
  ring

theorem mean_bound (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) :
    |meanData D hδ ξ S hball t|≤‖S‖*profile t := by
  have H := angular_bound D hδ ξ S hball hr ht (fun _ => 1) (fun _ _ => by norm_num)
  unfold meanData
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by nlinarith [H])

def solution (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) :=
  ScaleSource.solution T (meanData D hδ ξ S hball)

def multiplier (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) :=
  ScaleSource.coefficient T (meanData D hδ ξ S hball)

theorem solution_bound (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : 1≤T) (ht : t≤T) :
    |solution D hδ ξ S hball T t|≤ScaleProfile.inverseConstant*‖S‖ :=
  ScaleProfile.solution_profile_bound hT ht (norm_nonneg S) (mean_continuous D hδ ξ S hball)
    (fun _s hs => mean_bound D hδ ξ S hball hr hs)

theorem multiplier_bound (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : 1≤T) :
    |multiplier D hδ ξ S hball T|≤(5/ScaleSource.gram)*‖S‖ :=
  ScaleProfile.coefficient_profile_bound hT (norm_nonneg S) (mean_continuous D hδ ξ S hball)
    (fun _s hs => mean_bound D hδ ξ S hball hr hs)

theorem solution_equation (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) :
    deriv (deriv (solution D hδ ξ S hball T)) t+2*p t*solution D hδ ξ S hball T t=
      angularSource δ ξ (physicalData D (δ^2) ξ S) (fun _ => 1) t/2-
        multiplier D hδ ξ S hball T*ScaleSource.source t := by
  have H := ScaleSource.solution_equation T t (mean_continuous D hδ ξ S hball)
  rw [mean_agrees D hδ ξ S hball hr ht] at H
  exact H

theorem solution_trace (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (hT : 1≤T) :
    solution D hδ ξ S hball T T=0 :=
  ScaleSource.solution_trace T _ (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (ScaleProfile.z_half hT)))

theorem solution_inner_limit (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) :
    Tendsto (solution D hδ ξ S hball T) atBot
      (𝓝 (ScaleInner.innerValue T (meanData D hδ ξ S hball))) :=
  ScaleInner.solution_inner_limit (mean_continuous D hδ ξ S hball)
    (ScaleProfile.profile_integrable (norm_nonneg S) (mean_continuous D hδ ξ S hball)
      (fun _s hs => mean_bound D hδ ξ S hball hr hs))

end PDELibNextR12.ScaleDomain
