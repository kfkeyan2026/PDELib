import PDELibNextR18.Bubble.NonlinearCorrection
import PDELibNextR18.Bubble.NonlinearWeakBase

/-!
# Constructed nonlinear correction in the actual local Dirichlet complement

Original private PDELib R18 proofs by OpenAI Codex /root. Every source, field,
and multiplier below is the actual constructed one. The only analytic size
condition for existence is explicit smallness of the original weighted source.
The equation is local to the inner disk and augmented by three multipliers;
neither their vanishing nor a general-domain bubble branch is asserted.
Inherited authorship and personal research-use restrictions are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR18.NonlinearWeak
open PDELibNextR7.MovingProjection
open PDELibNextR7.Nonlinear.Exponential
open PDELibNextR8 WeightedSource LocalFourierSource
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR17
open PDELibNextR16.FullLinear (inverseConstant)
open NonlinearCorrection

/-- A genuine continuous full-plane representative. Only tests supported in
the inner disk are used for its PDE; no global zero-extension PDE is claimed. -/
def field (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1) : ℂ → ℝ :=
  ZeroExtension.field δ T ξ
    (kernelValue D hδ ξ hball hr hT S u hu : DirichletSpace.Space δ T ξ)

theorem field_continuous (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1) : Continuous (field D hδ ξ hball hr hT S u hu) :=
  ZeroExtension.field_continuous δ T ξ _

theorem field_on (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1) {x : ℂ} (hx : x∈closedBall ξ (δ*Real.exp T)) :
    field D hδ ξ hball hr hT S u hu x=
      PDELibNextR16.FullLinear.fullField D hδ ξ T (source D hδ ξ S u hu) hball x :=
  ZeroExtension.field_on δ T ξ _ hx

theorem field_boundary (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1) {x : ℂ} (hx : x∈sphere ξ (δ*Real.exp T)) :
    field D hδ ξ hball hr hT S u hu x=0 := by
  unfold field
  rw [ZeroExtension.field_on δ T ξ _ (sphere_subset_closedBall hx)]
  exact DirichletSpace.trace δ T ξ _ ⟨x,sphere_subset_closedBall hx⟩
    (by simpa only [mem_sphere,dist_eq_norm] using hx)

theorem field_coordinate (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1)
    (H : u=operator D hδ ξ hball hr hT (source D hδ ξ S u hu)) (x : D.region) :
    field D hδ ξ hball hr hT S u hu x=u x := by
  have E := congrArg (fun v : Space D => v x)
    (fixedpoint_extension D hδ ξ hball hr hT S u hu H)
  exact E.symm

theorem source_physical (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1)
    (H : u=operator D hδ ξ hball hr hT (source D hδ ξ S u hu))
    {x : ℂ} (hx : x∈D.region) :
    physicalData D (δ^2) ξ (source D hδ ξ S u hu) x=
      physicalData D (δ^2) ξ S x-Real.exp (wholeBubble (δ^2) ξ x)*
        remainder (field D hδ ξ hball hr hT S u hu x) := by
  rw [physicalData_inside D (δ^2) ξ _ hx,physicalData_inside D (δ^2) ξ S hx]
  rw [show field D hδ ξ hball hr hT S u hu x=u ⟨x,hx⟩ from
    field_coordinate D hδ ξ hball hr hT S u hu H ⟨x,hx⟩]
  exact source_decode D hδ ξ S u hu ⟨x,hx⟩

/-- Actual local nonlinear weak PDE for the constructed fixed point, with all
integrability statements and original-source multipliers explicit. -/
theorem physical_weak_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1)
    (H : u=operator D hδ ξ hball hr hT (source D hδ ξ S u hu))
    {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (hfdisk : tsupport f⊆ball ξ (δ*Real.exp T)) :
    Integrable (fun x : ℂ => field D hδ ξ hball hr hT S u hu x*Laplacian.laplacian f x) ∧
    Integrable (fun x : ℂ => Real.exp (wholeBubble (δ^2) ξ x)*
      (Real.exp (field D hδ ξ hball hr hT S u hu x)-1)*f x) ∧
    Integrable (fun x : ℂ => NonlinearWeakBase.forcing D hδ ξ T S
      (source D hδ ξ S u hu) hball x*f x) ∧
    (∫x : ℂ,field D hδ ξ hball hr hT S u hu x*Laplacian.laplacian f x)+
      (∫x : ℂ,Real.exp (wholeBubble (δ^2) ξ x)*
        (Real.exp (field D hδ ξ hball hr hT S u hu x)-1)*f x)=
      ∫x : ℂ,NonlinearWeakBase.forcing D hδ ξ T S (source D hδ ξ S u hu) hball x*f x := by
  apply NonlinearWeakBase.physical_nonlinear_weak_integrable D hδ ξ S
    (source D hδ ξ S u hu) hball hr (field_continuous D hδ ξ hball hr hT S u hu)
    (fun x hx => field_on D hδ ξ hball hr hT S u hu (ball_subset_closedBall hx))
    (fun x hx => source_physical D hδ ξ hball hr hT S u hu H
      (hball (closedBall_subset_closedBall hr (ball_subset_closedBall hx)))) hf hs hfdisk

end PDELibNextR18.NonlinearWeak
