import PDELibNextR16.Bubble.LowWeakPeriod
import PDELibNextR14.Bubble.PhysicalWeakArea

/-!
# Genuine low-mode ODE to Cartesian weak PDE away from the center

Original private PDELib R16 proof, OpenAI Codex. A classical separated radial
ODE, actual field/source pullback identities, and local continuity imply the
Cartesian weak identity. The complete angular period and area Jacobian are
proved from inherited cutoff and change-of-variables results. No desired weak
PDE is an input. Preserve inherited author/source notices; private research use.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR16.LowWeakPhysical
open PDELibNextR11 HighWeakSeries HighWeakTensor
open PDELibNextR12 GeneralWeakTest
open PDELibNextR13 PolarDifferential PolarSupport
open PDELibNextR14 PhysicalWeakGeometry PhysicalWeakArea PeriodicWeak
open PDELibBubble.Jacobi (p)

/-- Local continuity on the punctured disk suffices for an actual compact
physical pairing, because the test is supported there. -/
theorem pairing_continuous {δ T : ℝ} (ξ : ℂ) {u f : ℂ → ℝ}
    (hu : ∀x∈Metric.ball ξ (δ*Real.exp T), x≠ξ → ContinuousAt u x)
    (hf : Continuous f) (hξ : ξ∉tsupport f)
    (hs : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    Continuous (fun x => u x*f x) := by
  apply continuous_mul_on_support hf
  intro x hx
  exact hu x (hs hx) (fun he => hξ (he ▸ hx))

/-- Actual separated low-mode ODE transported to the original Cartesian plane.
Identities are needed only on allowed circles; values outside the disk never
enter. The test may cross the angular seam but its closed support avoids ξ. -/
theorem off_center {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (T : ℝ) (b : Bool) (n : ℝ)
    {v g : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (hg : Continuous g)
    (he : ∀t, deriv (deriv v) t+(2*p t-n^2)*v t=g t)
    (pa : Function.Periodic (angular b n) (2*Real.pi))
    (u G : ℂ → ℝ)
    (hu : ∀x∈Metric.ball ξ (δ*Real.exp T), x≠ξ → ContinuousAt u x)
    (hG : ∀x∈Metric.ball ξ (δ*Real.exp T), x≠ξ → ContinuousAt G x)
    (hup : ∀t≤T, ∀θ∈Ioo (-Real.pi) Real.pi,
      u (point δ ξ t θ)=v t*angular b n θ)
    (hGp : ∀t≤T, ∀θ∈Ioo (-Real.pi) Real.pi,
      (δ*Real.exp t)^2*G (point δ ξ t θ)=g t*angular b n θ)
    {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hsf : HasCompactSupport f)
    (hξ : ξ∉tsupport f) (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    (∫x : ℂ,u x*adjoint δ ξ f x)=(∫x : ℂ,G x*f x) := by
  have haξ : ξ∉tsupport (adjoint δ ξ f) := fun hx => hξ (adjoint_support δ ξ f hx)
  have has : tsupport (adjoint δ ξ f) ⊆ Metric.ball ξ (δ*Real.exp T) :=
    (adjoint_support δ ξ f).trans hfdisk
  have hcU : Continuous (fun x => u x*adjoint δ ξ f x) :=
    pairing_continuous ξ hu (adjoint_continuous hδ ξ hf) haξ has
  have hcG : Continuous (fun x => G x*f x) :=
    pairing_continuous ξ hG hf.continuous hξ hfdisk
  have hsa : HasCompactSupport (adjoint δ ξ f) :=
    hsf.of_isClosed_subset (isClosed_tsupport _) (adjoint_support δ ξ f)
  have hξU : ξ∉tsupport (fun x => u x*adjoint δ ξ f x) :=
    fun hx => haξ (tsupport_mul_subset_right hx)
  have hξG : ξ∉tsupport (fun x => G x*f x) :=
    fun hx => hξ (tsupport_mul_subset_right hx)
  rw [log_area_tfirst hδ ξ hcU hsa.mul_left hξU,
    log_area_tfirst hδ ξ hcG hsf.mul_left hξG]
  have hfc : tsupport f ⊆ Metric.closedBall ξ (δ*Real.exp T) :=
    hfdisk.trans Metric.ball_subset_closedBall
  have Ueq : (fun t : ℝ => ∫θ in Ioo (-Real.pi) Real.pi,
      (δ*Real.exp t)^2*(u (point δ ξ t θ)*adjoint δ ξ f (point δ ξ t θ)))=
      (fun t : ℝ => ∫θ in Ioo (-Real.pi) Real.pi,
        v t*angular b n θ*test (pullback δ ξ f) (t,θ)) := by
    funext t
    apply setIntegral_congr_fun measurableSet_Ioo
    intro θ hθ
    dsimp only
    by_cases ht : t≤T
    · rw [hup t ht θ hθ,physical_adjoint_pullback hδ ξ hf]
      unfold adjoint
      ring
    · have hp : point δ ξ t θ∉tsupport f := by
        intro hh
        have H := hfc hh
        simp only [Metric.mem_closedBall,dist_eq_norm] at H
        rw [PhysicalWeakGeometry.point_distance hδ] at H
        exact ht (Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hδ).mp H))
      have A := image_eq_zero_of_notMem_tsupport (fun hh => hp (adjoint_support δ ξ f hh))
      rw [physical_adjoint_pullback hδ ξ hf]
      change (δ*Real.exp t)^2*(u (point δ ξ t θ)*adjoint δ ξ f (point δ ξ t θ))=
        v t*angular b n θ*((δ*Real.exp t)^2*adjoint δ ξ f (point δ ξ t θ))
      rw [A]
      ring
  have Geq : (fun t : ℝ => ∫θ in Ioo (-Real.pi) Real.pi,
      (δ*Real.exp t)^2*(G (point δ ξ t θ)*f (point δ ξ t θ)))=
      (fun t : ℝ => ∫θ in Ioo (-Real.pi) Real.pi,
        g t*angular b n θ*pullback δ ξ f (t,θ)) := by
    funext t
    apply setIntegral_congr_fun measurableSet_Ioo
    intro θ hθ
    dsimp only
    by_cases ht : t≤T
    · rw [←mul_assoc,hGp t ht θ hθ]
      rfl
    · have hp : point δ ξ t θ∉tsupport f := by
        intro hh
        have H := hfc hh
        simp only [Metric.mem_closedBall,dist_eq_norm] at H
        rw [PhysicalWeakGeometry.point_distance hδ] at H
        exact ht (Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hδ).mp H))
      have Z := image_eq_zero_of_notMem_tsupport hp
      simp only [pullback,Z,mul_zero]
  change (∫t : ℝ, (fun t : ℝ => ∫θ in Ioo (-Real.pi) Real.pi,
      (δ*Real.exp t)^2*(u (point δ ξ t θ)*adjoint δ ξ f (point δ ξ t θ))) t)=
    (∫t : ℝ, (fun t : ℝ => ∫θ in Ioo (-Real.pi) Real.pi,
      (δ*Real.exp t)^2*(G (point δ ξ t θ)*f (point δ ξ t θ))) t)
  rw [Ueq,Geq]
  exact LowWeakPeriod.physical_period hδ ξ b n hv hg he pa hf hsf hξ

/-- The physical pairings in the bridge are genuinely integrable. -/
theorem pairings_integrable {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u G f : ℂ → ℝ}
    (hu : ∀x∈Metric.ball ξ (δ*Real.exp T), x≠ξ → ContinuousAt u x)
    (hG : ∀x∈Metric.ball ξ (δ*Real.exp T), x≠ξ → ContinuousAt G x)
    (hf : ContDiff ℝ 2 f) (hsf : HasCompactSupport f)
    (hξ : ξ∉tsupport f) (hfdisk : tsupport f ⊆ Metric.ball ξ (δ*Real.exp T)) :
    Integrable (fun x => u x*adjoint δ ξ f x) ∧ Integrable (fun x => G x*f x) := by
  have hsa : HasCompactSupport (adjoint δ ξ f) :=
    hsf.of_isClosed_subset (isClosed_tsupport _) (adjoint_support δ ξ f)
  constructor
  · apply (pairing_continuous ξ hu (adjoint_continuous hδ ξ hf)
      (fun hx => hξ (adjoint_support δ ξ f hx)) ((adjoint_support δ ξ f).trans hfdisk)).integrable_of_hasCompactSupport
    exact hsa.mul_left
  · exact (pairing_continuous ξ hG hf.continuous hξ hfdisk).integrable_of_hasCompactSupport hsf.mul_left

end PDELibNextR16.LowWeakPhysical
