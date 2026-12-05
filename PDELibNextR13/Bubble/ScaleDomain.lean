import PDELibNextR13.Bubble.ScaleUniform
import PDELibNextR12.Bubble.ScaleDomain
import PDELibNextR12.Bubble.PhysicalScaleMoments

/-!
# Actual original-domain mean to the solution-orthogonal scale inverse

Original private PDELib R13 proofs, 2026. This connects the new augmented
solution-orthogonal radial inverse to precisely the inherited WeightedSource
and its true average a0/2. The source is not replaced by an abstract datum.
The ODE, physical-source bounds, actual outer trace, finite inner value and
zero planar solution moment all follow from the constructed inverse. The
remaining angular and noncircular boundary channels are not asserted here.
Inherited authorship and private research restrictions are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR13.ScaleDomain
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibBubble.Jacobi (p z)
open PDELibBubble.HalfLine (weight total)
open PDELibNextR12.ScaleDomain (meanData mean_continuous mean_agrees mean_integral mean_bound)
open PDELibNextR12
open ScaleResolvent (threshold)

/-- The same physical mean used in R12, now with actual solution orthogonality. -/
def solution (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) :=
  ScaleOrthogonal.solution T (meanData D hδ ξ S hball)

def multiplier (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) :=
  ScaleOrthogonal.multiplier T (meanData D hδ ξ S hball)

def innerValue (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) :=
  ScaleOrthogonal.innerValue T (meanData D hδ ξ S hball)

theorem mean_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) : IntegrableOn (weight (meanData D hδ ξ S hball)) (Iic T) :=
  ScaleProfile.profile_integrable (norm_nonneg S) (mean_continuous D hδ ξ S hball)
    (fun _s hs => mean_bound D hδ ξ S hball hr hs)

theorem mean_total_bound (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) :
    total T (weight (meanData D hδ ξ S hball))≤5*‖S‖ :=
  ScaleProfile.profile_total_bound (by linarith [ScaleResolvent.threshold_ge_eight])
    (norm_nonneg S) (mean_continuous D hδ ξ S hball)
    (fun _s hs => mean_bound D hδ ξ S hball hr hs)

theorem solution_continuous (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) :
    Continuous (solution D hδ ξ S hball T) :=
  ScaleOrthogonal.solution_continuous T (mean_continuous D hδ ξ S hball)

/-- No moment on the solution is supplied as a hypothesis. -/
theorem solution_orthogonal (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hT : threshold≤T) : ScaleResolvent.moment (solution D hδ ξ S hball T)=0 :=
  ScaleOrthogonal.solution_orthogonal hT (mean_continuous D hδ ξ S hball)

/-- Uniform bound in the original WeightedSource norm. -/
theorem solution_bound (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) (ht : t≤T) :
    |solution D hδ ξ S hball T t|≤(5*ScaleUniform.inverseConstant)*‖S‖ := by
  have A := ScaleUniform.solution_bound hT ht (mean_continuous D hδ ξ S hball)
    (mean_integrable D hδ ξ S hball hr)
  have B := mul_le_mul_of_nonneg_left (mean_total_bound D hδ ξ S hball hr hT)
    ScaleUniform.inverseConstant_pos.le
  exact A.trans (B.trans_eq (by ring))

theorem multiplier_bound (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) :
    |multiplier D hδ ξ S hball T|≤(5*ScaleUniform.multiplierConstant)*‖S‖ := by
  have A := ScaleUniform.multiplier_bound hT (mean_continuous D hδ ξ S hball)
    (mean_integrable D hδ ξ S hball hr)
  have B := mul_le_mul_of_nonneg_left (mean_total_bound D hδ ξ S hball hr hT)
    ScaleUniform.multiplierConstant_pos.le
  exact A.trans (B.trans_eq (by ring))

/-- Actual equation with the original physical source, not its chosen extension. -/
theorem solution_equation (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) :
    deriv (deriv (solution D hδ ξ S hball T)) t+2*p t*solution D hδ ξ S hball T t=
      angularSource δ ξ (physicalData D (δ^2) ξ S) (fun _ => 1) t/2-
        multiplier D hδ ξ S hball T*ScaleSource.source t := by
  have H := ScaleOrthogonal.solution_equation T t (mean_continuous D hδ ξ S hball)
  rw [mean_agrees D hδ ξ S hball hr ht] at H
  exact H

theorem solution_trace (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hT : threshold≤T) : solution D hδ ξ S hball T T=0 :=
  ScaleOrthogonal.solution_trace hT _

theorem solution_inner_limit (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) : Tendsto (solution D hδ ξ S hball T) atBot
      (𝓝 (innerValue D hδ ξ S hball T)) :=
  ScaleOrthogonal.solution_inner_limit (mean_continuous D hδ ξ S hball)
    (mean_integrable D hδ ξ S hball hr)

theorem innerValue_bound (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : threshold≤T) :
    |innerValue D hδ ξ S hball T|≤(5*ScaleUniform.inverseConstant)*‖S‖ := by
  have A := ScaleUniform.innerValue_bound hT (mean_continuous D hδ ξ S hball)
    (mean_integrable D hδ ξ S hball hr)
  have B := mul_le_mul_of_nonneg_left (mean_total_bound D hδ ξ S hball hr hT)
    ScaleUniform.inverseConstant_pos.le
  exact A.trans (B.trans_eq (by ring))

/-- The physical solution-moment density is integrable, independently of its zero value. -/
theorem solution_density_integrable (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) :
    Integrable (PhysicalScaleMoments.density δ (solution D hδ ξ S hball T)) :=
  PhysicalScaleMoments.density_integrable hδ (solution_continuous D hδ ξ S hball T)

/-- Genuine planar solution scale orthogonality, obtained from actual polar area. -/
theorem solution_area_orthogonal (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hT : threshold≤T) :
    (∫x : ℂ, PhysicalScaleMoments.density δ (solution D hδ ξ S hball T) x)=0 := by
  rw [PhysicalScaleMoments.area_pairing hδ]
  have H := solution_orthogonal D hδ ξ S hball hT
  change PhysicalScaleMoments.pairing (solution D hδ ξ S hball T)=0 at H
  rw [H,mul_zero]

/-- The same true planar density translated to the actual moving center. -/
theorem centered_density_integrable (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) :
    Integrable (fun x : ℂ => PhysicalScaleMoments.density δ
      (solution D hδ ξ S hball T) (x-ξ)) := by
  simpa only [sub_eq_add_neg] using (solution_density_integrable D hδ ξ S hball T).comp_add_right (-ξ)

theorem centered_area_orthogonal (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hT : threshold≤T) :
    (∫x : ℂ, PhysicalScaleMoments.density δ (solution D hδ ξ S hball T) (x-ξ))=0 := by
  rw [integral_sub_right_eq_self]
  exact solution_area_orthogonal D hδ ξ S hball hT

end PDELibNextR13.ScaleDomain
