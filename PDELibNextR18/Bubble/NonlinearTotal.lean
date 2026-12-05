import PDELibNextR18.Bubble.NonlinearWeak
import PDELibNextR18.Bubble.BubbleWeak

/-!
# An actual local augmented exponential PDE, with constructed correction

Original private PDELib R18 proofs by OpenAI Codex /root. The total field is
the actual whole bubble plus the constructed correction. Its boundary value
is the whole bubble, not homogeneous Dirichlet data. Its three actual
multipliers remain on the right-hand side. No reduced equation is assumed.
Inherited authorship and personal research-use restrictions are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR18.NonlinearTotal
open PDELibNextR7.MovingProjection
open PDELibNextR8 WeightedSource
open PDELibNextR13.ScaleResolvent (threshold)
open PDELibNextR16.FullLinear (inverseConstant)
open NonlinearCorrection

def field (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1) (x : ℂ) : ℝ :=
  wholeBubble (δ^2) ξ x+NonlinearWeak.field D hδ ξ hball hr hT S u hu x

theorem field_continuous (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1) : Continuous (field D hδ ξ hball hr hT S u hu) :=
  (wholeBubble_continuous (sq_pos_of_pos hδ) ξ).add
    (NonlinearWeak.field_continuous D hδ ξ hball hr hT S u hu)

theorem field_boundary (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1) {x : ℂ} (hx : x∈sphere ξ (δ*Real.exp T)) :
    field D hδ ξ hball hr hT S u hu x=wholeBubble (δ^2) ξ x := by
  rw [field,NonlinearWeak.field_boundary D hδ ξ hball hr hT S u hu hx,add_zero]

/-- The actual total field satisfies ΔU+exp U = original forcing minus the
three constructed multipliers, in the inner disk, including its center. -/
theorem physical_weak_integrable (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S u : Space D) (hu : ‖u‖≤1)
    (H : u=operator D hδ ξ hball hr hT (source D hδ ξ S u hu))
    {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (hfdisk : tsupport f⊆ball ξ (δ*Real.exp T)) :
    Integrable (fun x : ℂ => field D hδ ξ hball hr hT S u hu x*Laplacian.laplacian f x) ∧
    Integrable (fun x : ℂ => Real.exp (field D hδ ξ hball hr hT S u hu x)*f x) ∧
    Integrable (fun x : ℂ => NonlinearWeakBase.forcing D hδ ξ T S
      (source D hδ ξ S u hu) hball x*f x) ∧
    (∫x : ℂ,field D hδ ξ hball hr hT S u hu x*Laplacian.laplacian f x)+
      (∫x : ℂ,Real.exp (field D hδ ξ hball hr hT S u hu x)*f x)=
      ∫x : ℂ,NonlinearWeakBase.forcing D hδ ξ T S (source D hδ ξ S u hu) hball x*f x := by
  obtain ⟨iU,iN,iF,hU⟩ := NonlinearWeak.physical_weak_integrable D hδ ξ hball hr hT S u hu H hf hs hfdisk
  obtain ⟨iB,iV,hB⟩ := BubbleWeak.weak_integrable (sq_pos_of_pos hδ) ξ hf hs
  have eL : (fun x : ℂ => field D hδ ξ hball hr hT S u hu x*Laplacian.laplacian f x)=
      (fun x => wholeBubble (δ^2) ξ x*Laplacian.laplacian f x)+
      (fun x => NonlinearWeak.field D hδ ξ hball hr hT S u hu x*Laplacian.laplacian f x) := by
    funext x
    simp only [field,Pi.add_apply,add_mul]
  have eE : (fun x : ℂ => Real.exp (field D hδ ξ hball hr hT S u hu x)*f x)=
      (fun x => Real.exp (wholeBubble (δ^2) ξ x)*f x)+
      (fun x => Real.exp (wholeBubble (δ^2) ξ x)*
        (Real.exp (NonlinearWeak.field D hδ ξ hball hr hT S u hu x)-1)*f x) := by
    funext x
    simp only [field,Real.exp_add,Pi.add_apply]
    ring
  refine ⟨?_,?_,iF,?_⟩
  · rw [eL]
    exact iB.add iU
  · rw [eE]
    exact iV.add iN
  · rw [eL,eE]
    change (∫x : ℂ,wholeBubble (δ^2) ξ x*Laplacian.laplacian f x+
      NonlinearWeak.field D hδ ξ hball hr hT S u hu x*Laplacian.laplacian f x)+
      (∫x : ℂ,Real.exp (wholeBubble (δ^2) ξ x)*f x+
        Real.exp (wholeBubble (δ^2) ξ x)*
          (Real.exp (NonlinearWeak.field D hδ ξ hball hr hT S u hu x)-1)*f x)=_
    rw [integral_add iB iU,integral_add iV iN]
    linarith

/-- The explicit source-smallness condition produces an actual nonlinear weak
solution. It does not take a linear inverse, nonlinear solution, or modulation
equation as a hypothesis. The fixed-point uniqueness is intentionally separate. -/
theorem exists_solution (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (hball : closedBall ξ r⊆D.region) (hr : δ*Real.exp T≤r) (hT : threshold≤T)
    (S : Space D) (hsmall : inverseConstant*‖S‖≤radius/2) :
    ∃ u : Space D, ∃ hu : ‖u‖≤radius,
      u=operator D hδ ξ hball hr hT (source D hδ ξ S u (hu.trans radius_le_one)) ∧
      ‖u‖≤2*inverseConstant*‖S‖ ∧
      ∀ (f : ℂ → ℝ), ContDiff ℝ 2 f → HasCompactSupport f →
        tsupport f⊆ball ξ (δ*Real.exp T) →
        (∫x : ℂ,field D hδ ξ hball hr hT S u (hu.trans radius_le_one) x*Laplacian.laplacian f x)+
          (∫x : ℂ,Real.exp (field D hδ ξ hball hr hT S u (hu.trans radius_le_one) x)*f x)=
          ∫x : ℂ,NonlinearWeakBase.forcing D hδ ξ T S
            (source D hδ ξ S u (hu.trans radius_le_one)) hball x*f x := by
  obtain ⟨u,hu,H,hn,_⟩ := exists_correction D hδ ξ hball hr hT S hsmall
  refine ⟨u,hu,H,hn,?_⟩
  intro f hf hs hd
  exact (physical_weak_integrable D hδ ξ hball hr hT S u (hu.trans radius_le_one) H hf hs hd).2.2.2

end PDELibNextR18.NonlinearTotal
