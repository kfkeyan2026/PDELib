import PDELibNextR21.Bubble.WeakFourierEquation

/-!
# Local continuous physical fields give actual weak Fourier equations

Original private PDELib R21 proofs by OpenAI Codex, 2026. The Tietze extension
is constructed from closed-disk continuity and used only as an ambient
continuous representative. Actual weak test products and Fourier pairings are
proved unchanged. No PDE or differentiability outside the disk is required;
values there may be arbitrary. Inherited authorship and private-use scope remain.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace PDELibNextR21.WeakFourierLocal
open PDELibNextR19.ClassicalFourierCalculus
open PDELibNextR19.ClassicalFourier
open PDELibNextR15.WeakRemovableBasic
open PDELibNextR21.WeakFourierEquation
open PDELibNextR20.ContinuousDiskExtension

/-- Actual compact weak tests ignore every off-disk value. -/
theorem weak_congr {δ T : ℝ} {ξ : ℂ} {u v F G : ℂ → ℝ}
    (hu : EqOn v u (Metric.closedBall ξ (δ*Real.exp T)))
    (hF : EqOn G F (Metric.closedBall ξ (δ*Real.exp T)))
    (hw : WeakEquation δ ξ T u F) : WeakEquation δ ξ T v G := by
  intro φ hφ hc hs
  have L : (fun x => v x*adjoint
      (fun y => Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ y)) φ x)=
      fun x => u x*adjoint
      (fun y => Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ y)) φ x := by
    funext x
    by_cases hx : x∈tsupport φ
    · rw [hu (Metric.ball_subset_closedBall (hs hx))]
    · have H : adjoint (fun y => Real.exp
          (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ y)) φ x=0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (adjoint_support _ φ h))
      simp only [H,mul_zero]
  have R : (fun x => G x*φ x)=fun x => F x*φ x := by
    funext x
    by_cases hx : x∈tsupport φ
    · rw [hF (Metric.ball_subset_closedBall (hs hx))]
    · simp only [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  simpa only [L,R] using hw φ hφ hc hs

/-- Both actual extensions still satisfy precisely the same disk weak equation. -/
theorem extension_weak {δ T : ℝ} (ξ : ℂ) {u F : ℂ → ℝ}
    (hu : ContinuousOn u (Metric.closedBall ξ (δ*Real.exp T)))
    (hF : ContinuousOn F (Metric.closedBall ξ (δ*Real.exp T)))
    (hw : WeakEquation δ ξ T u F) :
    WeakEquation δ ξ T (extension ξ (δ*Real.exp T) u hu)
      (extension ξ (δ*Real.exp T) F hF) :=
  weak_congr (fun _ hx => extension_agrees ξ (δ*Real.exp T) u hu hx)
    (fun _ hx => extension_agrees ξ (δ*Real.exp T) F hF hx) hw

/-- The original Fourier coefficients satisfy a second-order weak ODE with
only closed-disk continuity; no global continuity or classical PDE is assumed. -/
theorem second {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) {u F : ℂ → ℝ}
    (hu : ContinuousOn u (Metric.closedBall ξ (δ*Real.exp T)))
    (hF : ContinuousOn F (Metric.closedBall ξ (δ*Real.exp T)))
    (hw : WeakEquation δ ξ T u F)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ Iio T) (b : Bool) (n : ℕ) :
    (∫t : ℝ, deriv (deriv η) t*coefficient δ ξ u b n t)=
      ∫t : ℝ, η t*(((n:ℝ)^2-2*PDELibBubble.Jacobi.p t)*coefficient δ ξ u b n t+
        PDELibNextR8.FourierSource.angularSource δ ξ F (trig b n) t) := by
  let v := extension ξ (δ*Real.exp T) u hu
  let G := extension ξ (δ*Real.exp T) F hF
  have H := WeakFourierEquation.second hδ ξ v.continuous G.continuous
    (extension_weak ξ hu hF hw) hη hc hs b n
  have ηzero (t : ℝ) (ht : ¬t≤T) : η t=0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => ht (le_of_lt (hs hm)))
  have ηsecondzero (t : ℝ) (ht : ¬t≤T) : deriv (deriv η) t=0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => ht (le_of_lt
      (hs (tsupport_deriv_subset (tsupport_deriv_subset hm)))))
  calc
    _ = ∫t : ℝ, deriv (deriv η) t*coefficient δ ξ v b n t := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        by_cases ht : t≤T
        · dsimp only [v]
          rw [coefficient_agrees hδ ξ u hu b n ht]
        · simp only [ηsecondzero t ht,zero_mul]
    _ = _ := H
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        by_cases ht : t≤T
        · dsimp [v,G]
          rw [coefficient_agrees hδ ξ u hu b n ht,angularSource_eq,angularSource_eq,
            coefficient_agrees hδ ξ F hF b n ht]
        · simp only [ηzero t ht,zero_mul]

end PDELibNextR21.WeakFourierLocal
