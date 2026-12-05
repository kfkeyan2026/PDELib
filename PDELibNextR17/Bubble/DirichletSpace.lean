import PDELibNextR17.Bubble.MomentFunctional

/-!
# The actual closed space of continuous zero-trace functions on the local disk

Original private PDELib R17 implementation by OpenAI Codex /gram_r17.
The trace condition is pointwise on the true outer circle. Its closedness is
proved from continuous point evaluations; no PDE or invertibility assumption
is made. All inherited authorship and personal research-use notices remain.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
namespace PDELibNextR17.DirichletSpace

abbrev Ambient (δ T : ℝ) (ξ : ℂ) := C(Metric.closedBall ξ (δ*Real.exp T),ℝ)

/-- Actual vanishing on every point of the outer circle. -/
def zeroTrace (δ T : ℝ) (ξ : ℂ) : Submodule ℝ (Ambient δ T ξ) where
  carrier := {u | ∀ x : Metric.closedBall ξ (δ*Real.exp T),
    ‖(x:ℂ)-ξ‖=δ*Real.exp T → u x=0}
  zero_mem' := by intro x _;rfl
  add_mem' := by intro u v hu hv x hx;exact (by change u x+v x=0;rw [hu x hx,hv x hx,add_zero])
  smul_mem' := by intro a u hu x hx;change a*u x=0;rw [hu x hx,mul_zero]

abbrev Space (δ T : ℝ) (ξ : ℂ) := zeroTrace δ T ξ

@[simp] theorem mem_zeroTrace (δ T : ℝ) (ξ : ℂ) (u : Ambient δ T ξ) :
    u∈zeroTrace δ T ξ ↔ ∀ x : Metric.closedBall ξ (δ*Real.exp T),
      ‖(x:ℂ)-ξ‖=δ*Real.exp T → u x=0 := Iff.rfl

/-- Closedness is obtained as the intersection of actual evaluation kernels. -/
theorem zeroTrace_closed (δ T : ℝ) (ξ : ℂ) :
    IsClosed (zeroTrace δ T ξ : Set (Ambient δ T ξ)) := by
  have E : (zeroTrace δ T ξ : Set (Ambient δ T ξ))=
      ⋂ x : Metric.closedBall ξ (δ*Real.exp T),
        ⋂ _ : ‖(x:ℂ)-ξ‖=δ*Real.exp T,
          ((ContinuousMap.evalCLM ℝ x : Ambient δ T ξ →L[ℝ] ℝ).ker : Set (Ambient δ T ξ)) := by
    ext u
    simp [mem_zeroTrace]
  rw [E]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    (ContinuousMap.evalCLM ℝ x : Ambient δ T ξ →L[ℝ] ℝ).isClosed_ker

instance completeSpace (δ T : ℝ) (ξ : ℂ) : CompleteSpace (Space δ T ξ) :=
  (zeroTrace_closed δ T ξ).completeSpace_coe

/-- The boundary trace of a vector of the closed Dirichlet space. -/
theorem trace (δ T : ℝ) (ξ : ℂ) (u : Space δ T ξ)
    (x : Metric.closedBall ξ (δ*Real.exp T)) (hx : ‖(x:ℂ)-ξ‖=δ*Real.exp T) :
    (u : Ambient δ T ξ) x=0 := u.property x hx

end PDELibNextR17.DirichletSpace
