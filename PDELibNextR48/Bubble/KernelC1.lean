import PDELibNextR48.Analysis.L1Differentiation
import PDELibNextR48.Bubble.KernelDerivativeData
import PDELibNextR48.Bubble.KernelLipschitz
import PDELibNextR48.Bubble.KernelPointwiseC1

/-!
# C¹ of the unchanged physical tent kernels in L¹

Original private PDELib R48 proofs by OpenAI Codex /root. All domination and
measurability hypotheses are discharged for the original tent times Jacobi
kernel. Uniform bounds hold locally at positive scales on the actual compact
domain closure. The moving slope circles have zero area at the base parameter;
dominated convergence proves full L¹ differentiability and continuity of its
actual derivative. There is no claim of bounds uniform as the scale tends to
zero, no smoothing of the original tent and no assumed analytic estimate.
Inherited Mathlib and PDELib source/author notices are retained. Private
personal research only; no external publication or transmission.
-/
noncomputable section
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PDELibNextR48.KernelC1
open PDELibNextR7.MovingProjection
open PDELibNextR28.BubbleMomentModes (weight)
open PDELibNextR47.MomentKernelDual (Kernel)
open PDELibNextR48.KernelDerivativeData

/-- A two-point common bound controls the actual fderiv everywhere, including
its standard zero value at nondifferentiability points. -/
theorem weightDerivative_norm_le (D : Domain) (i : Fin 3)
    {p q : Parameter} {C η : ℝ} (hC : 0≤C) (hq : q∈ball p η)
    (hlip : ∀ x∈closure D.region, ∀ a∈ball p η, ∀ b∈ball p η,
      ‖weight a.1 a.2 i x-weight b.1 b.2 i x‖≤C*‖a-b‖)
    {x : ℂ} (hx : x∈closure D.region) : ‖weightDerivative i q x‖≤C := by
  apply norm_fderiv_le_of_lip' ℝ hC
  filter_upwards [isOpen_ball.mem_nhds hq] with r hr
  exact hlip x hx r hr q hq

/-- Spatial integrability of the actual parameter derivative, with no input
regularity assumption on a test function. -/
theorem weightDerivative_integrable (D : Domain) (i : Fin 3)
    {p : Parameter} (hp : 0<p.1) :
    Integrable (weightDerivative i p) (volume.restrict (closure D.region)) := by
  let : IsFiniteMeasure (volume.restrict (closure D.region)) :=
    isFiniteMeasure_restrict.mpr D.compact.measure_lt_top.ne
  obtain ⟨C,η,hC,hη,_hpos,hlip⟩ :=
    KernelLipschitz.exists_uniform_local_lipschitz D p hp i
  apply (integrable_const C).mono' (weightDerivative_stronglyMeasurable i hp).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) isClosed_closure.measurableSet] with x hx
  exact weightDerivative_norm_le D i hC.le (mem_ball_self hη) hlip hx

/-- The genuine derivative field as an L¹ equivalence class. -/
def derivativeKernel (D : Domain) (i : Fin 3) (p : Parameter) :
    Lp (Parameter →L[ℝ] ℝ) 1 (volume.restrict (closure D.region)) :=
  if hp : 0<p.1 then (weightDerivative_integrable D i hp).toL1 (weightDerivative i p) else 0

theorem derivativeKernel_eq (D : Domain) (i : Fin 3) {p : Parameter} (hp : 0<p.1) :
    derivativeKernel D i p = (weightDerivative_integrable D i hp).toL1 (weightDerivative i p) := by
  simp only [derivativeKernel,dite_eq_left hp]

theorem derivativeKernel_ae_eq (D : Domain) (i : Fin 3) {p : Parameter} (hp : 0<p.1) :
    (derivativeKernel D i p : ℂ → Parameter →L[ℝ] ℝ) =ᵐ[volume.restrict (closure D.region)]
      weightDerivative i p := by
  rw [derivativeKernel_eq D i hp]
  exact (weightDerivative_integrable D i hp).coeFn_toL1

/-- The actual bounded parameter derivative of the L¹ kernel. -/
def kernelDerivative (D : Domain) (i : Fin 3) (p : Parameter) : Parameter →L[ℝ] Kernel D :=
  L1Differentiation.derivativeOperator (volume.restrict (closure D.region)) (derivativeKernel D i p)

/-- Genuine Fréchet differentiability in the full L¹ norm, for every positive scale. -/
theorem kernel_hasFDerivAt (D : Domain) (i : Fin 3) {p : Parameter} (hp : 0<p.1) :
    HasFDerivAt (kernel D i) (kernelDerivative D i p) p := by
  let : IsFiniteMeasure (volume.restrict (closure D.region)) :=
    isFiniteMeasure_restrict.mpr D.compact.measure_lt_top.ne
  obtain ⟨C,η,_hC,hη,hpos,hlip⟩ :=
    KernelLipschitz.exists_uniform_local_lipschitz D p hp i
  have H := L1Differentiation.hasFDerivAt_of_dominated (kernel D i)
    (fun q x => weight q.1 q.2 i x) p (ball p η) (weightDerivative i p)
    (weightDerivative_integrable D i hp) (fun _ => C) (ball_mem_nhds p hη)
    (fun q hq => kernel_ae_eq D i (hpos q hq)) (integrable_const C)
    (by
      filter_upwards [ae_restrict_mem (μ := volume) isClosed_closure.measurableSet] with x hx
      exact fun q hq => hlip x hx q hq p (mem_ball_self hη))
    (ae_restrict_of_ae (weight_ae_hasFDerivAt i hp))
  simpa only [L1Differentiation.derivative_eq_operator,kernelDerivative,
    derivativeKernel_eq D i hp] using H

/-- At each positive base parameter, the derivative kernels vary continuously
in L¹ even though their pointwise slopes jump on moving null circles. -/
theorem derivativeKernel_continuousAt (D : Domain) (i : Fin 3)
    {p : Parameter} (hp : 0<p.1) : ContinuousAt (derivativeKernel D i) p := by
  let : IsFiniteMeasure (volume.restrict (closure D.region)) :=
    isFiniteMeasure_restrict.mpr D.compact.measure_lt_top.ne
  obtain ⟨C,η,hC,hη,hpos,hlip⟩ :=
    KernelLipschitz.exists_uniform_local_lipschitz D p hp i
  apply L1Differentiation.tendsto_L1_of_dominated (derivativeKernel D i)
    (derivativeKernel D i p) (weightDerivative i) (weightDerivative i p) (fun _ => 2*C)
  · filter_upwards [ball_mem_nhds p hη] with q hq
    exact derivativeKernel_ae_eq D i (hpos q hq)
  · exact derivativeKernel_ae_eq D i hp
  · exact integrable_const _
  · filter_upwards [ball_mem_nhds p hη] with q hq
    filter_upwards [ae_restrict_mem (μ := volume) isClosed_closure.measurableSet] with x hx
    have hq' := weightDerivative_norm_le D i hC.le hq hlip hx
    have hp' := weightDerivative_norm_le D i hC.le (mem_ball_self hη) hlip hx
    exact (norm_sub_le _ _).trans (by linarith)
  · exact ae_restrict_of_ae
      (KernelPointwiseC1.weight_ae_continuousAt_fderiv hp p.2 i)

/-- Operator-norm continuity of the actual L¹ derivative. -/
theorem kernelDerivative_continuousAt (D : Domain) (i : Fin 3)
    {p : Parameter} (hp : 0<p.1) : ContinuousAt (kernelDerivative D i) p := by
  exact (L1Differentiation.derivativeOperator (volume.restrict (closure D.region))).continuous.continuousAt.comp (derivativeKernel_continuousAt D i hp)

/-- The original physical kernel is C¹ in scale and both centre coordinates
on the complete positive-scale open parameter set. -/
theorem kernel_contDiffOn (D : Domain) (i : Fin 3) :
    ContDiffOn ℝ 1 (kernel D i) {p : Parameter | 0<p.1} := by
  have hs : IsOpen {p : Parameter | 0<p.1} := isOpen_lt continuous_const continuous_fst
  rw [show (1:WithTop ℕ∞) = 0+1 from rfl,contDiffOn_succ_iff_fderiv_of_isOpen hs]
  refine ⟨fun p hp => (kernel_hasFDerivAt D i hp).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · simp
  · rw [contDiffOn_zero]
    have hc : ContinuousOn (kernelDerivative D i) {p : Parameter | 0<p.1} :=
      fun p hp => (kernelDerivative_continuousAt D i hp).continuousWithinAt
    apply hc.congr
    intro p hp
    exact (kernel_hasFDerivAt D i hp).fderiv

end PDELibNextR48.KernelC1
