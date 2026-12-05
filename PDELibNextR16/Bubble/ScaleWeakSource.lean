import PDELibNextR16.Bubble.ScaleWeakData

/-!
# Original-domain forcing of the actual solution-orthogonal scale response

Original private PDELib R16 proofs by OpenAI Codex, 2026. The physical mean is
computed from the original WeightedSource. Agreement with the existing chosen
extension on every contained circle, including radius zero, proves the genuine
local continuity required for center removal. No global extension linearity or
weak PDE is assumed. Preserve inherited authorship and private research scope.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR16.ScaleWeakSource
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR13.PolarDifferential PDELibNextR13.PolarSupport
open PDELibNextR14.PhysicalSourceCenter
open PDELibNextR16.ScaleWeakData

/-- Actual radius coefficients are independent of the extension inside the known disk. -/
theorem radiusCoefficient_agrees (D : Domain) {δ r R : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hR : 0≤R) (hRr : R≤r) (k : ℝ → ℝ) :
    radiusCoefficient ξ (extension D (sq_pos_of_pos hδ) ξ S hball) k R=
      radiusCoefficient ξ (physicalData D (δ^2) ξ S) k R := by
  unfold radiusCoefficient
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  have hi : ξ+(R:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)∈Metric.closedBall ξ r := by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,
      Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR]
    exact hRr
  dsimp only
  rw [extension_agrees D (sq_pos_of_pos hδ) ξ S hball ⟨_,hi⟩,
    physicalData_inside D (δ^2) ξ S (hball hi)]

/-- The exact scale RHS, with the R13 constructed solution-orthogonality multiplier. -/
def physicalSource (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) : ℂ → ℝ :=
  source δ ξ (physicalData D (δ^2) ξ S)
    (PDELibNextR13.ScaleDomain.multiplier D hδ ξ S hball T)

theorem physicalSource_agrees (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {x : ℂ} (hx : x∈Metric.closedBall ξ (δ*Real.exp T)) :
    physicalSource D hδ ξ S hball T x=
      source δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball)
        (PDELibNextR13.ScaleDomain.multiplier D hδ ξ S hball T) x := by
  have hRr : ‖x-ξ‖≤r := by
    simpa only [dist_eq_norm] using (Metric.mem_closedBall.mp hx).trans hr
  unfold physicalSource ScaleWeakData.source
  rw [radiusCoefficient_agrees D hδ ξ S hball (norm_nonneg _) hRr]

/-- Continuity on the actual disk includes the source's correct, generally nonzero center. -/
theorem physicalSource_continuousOn (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) :
    ContinuousOn (physicalSource D hδ ξ S hball T) (Metric.closedBall ξ (δ*Real.exp T)) := by
  apply (source_continuous hδ ξ (extension D (sq_pos_of_pos hδ) ξ S hball).continuous
    (PDELibNextR13.ScaleDomain.multiplier D hδ ξ S hball T)).continuousOn.congr
  intro x hx
  exact physicalSource_agrees D hδ ξ S hball hr hx

@[simp] theorem physicalSource_center (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region) (T : ℝ) :
    physicalSource D hδ ξ S hball T ξ=physicalData D (δ^2) ξ S ξ :=
  source_center δ ξ _ _

/-- The physical force pulls back to the actual extended mean at precisely the permitted radii. -/
theorem physicalSource_pullback (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) (θ : ℝ) :
    (δ*Real.exp t)^2*physicalSource D hδ ξ S hball T (point δ ξ t θ)=
      PDELibNextR12.ScaleDomain.meanData D hδ ξ S hball t-
        PDELibNextR13.ScaleDomain.multiplier D hδ ξ S hball T*
          PDELibNextR12.ScaleSource.source t := by
  unfold physicalSource
  rw [source_pullback hδ ξ,
    PDELibNextR12.ScaleDomain.mean_agrees D hδ ξ S hball hr ht]

end PDELibNextR16.ScaleWeakSource
