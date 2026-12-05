import PDELibNextR19.Bubble.ClassicalFourierBounds
import PDELibNextR19.Bubble.ScaleUniqueness
import PDELibNextR19.Bubble.TranslationUniqueness
import PDELibNextR19.Bubble.HighUniqueness

/-!
# Actual classical bubble PDE kernel implies vanishing angular modes

Original private PDELib R19 proofs by OpenAI Codex, 2026. This bridge starts
with the physical PDE, a physical disk bound, and a physical zero boundary
trace. The actual integral coefficient equations and bounds are derived, then
the separately proved scale, translation, and high-channel uniqueness results
are applied. No coefficient ODE or coefficient bound is an extra hypothesis.
The result concerns a round disk with radius δ exp(T), T>0, and globally C²
functions; Fourier completeness and the value at the center are separate steps.
Inherited PDELib and mathlib authors are acknowledged. Private research only.
-/

noncomputable section
open Real Set
namespace PDELibNextR19.ClassicKernelModes
open PDELibBubble.Jacobi (p)
open PDELibNextR13.PolarDifferential
open PDELibNextR19.ClassicalFourier
open PDELibNextR19.ClassicalFourierBounds

/-- A physical homogeneous PDE on one actual circle produces the derivative
equation for its actual angular integral coefficient. -/
theorem coefficient_homogeneous_hasDerivAt {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (b : Bool) (n : ℕ) (t : ℝ)
    (hPDE : ∀θ, Laplacian.laplacian u (point δ ξ t θ)+
      Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ (point δ ξ t θ))*
        u (point δ ξ t θ)=0) :
    HasDerivAt (coefficientD δ ξ u b n)
      (((n:ℝ)^2-2*p t)*coefficient δ ξ u b n t) t := by
  have E := coefficient_equation (F := fun _ => 0) hδ ξ hu b n t hPDE
  have D := coefficientD_hasDerivAt δ ξ hu b n t
  rw [E] at D
  simpa [PDELibNextR8.FourierSource.angularSource] using D

/-- All actual cosine/sine coefficients vanish for a bounded classical physical
kernel function with zero outer trace. Only physical hypotheses are supplied. -/
theorem all_coefficients_zero {δ T M : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hb : ∀x∈Metric.closedBall ξ (δ*Real.exp T), |u x|≤M)
    (htrace : ∀x∈Metric.sphere ξ (δ*Real.exp T), u x=0)
    (hPDE : ∀t≤T, ∀θ, Laplacian.laplacian u (point δ ξ t θ)+
      Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ (point δ ξ t θ))*
        u (point δ ξ t θ)=0) :
    ∀b n t, t≤T → coefficient δ ξ u b n t=0 := by
  intro b n t ht
  have D (s : ℝ) (_hs : s≤T) := coefficient_hasDerivAt δ ξ hu b n s
  have DD (s : ℝ) (hs : s≤T) :=
    coefficient_homogeneous_hasDerivAt hδ ξ hu b n s (hPDE s hs)
  have B (s : ℝ) (hs : s≤T) := coefficient_bound hδ ξ hb b n hs
  have Z := coefficient_trace hδ ξ htrace b n
  by_cases hn0 : n=0
  · subst n
    apply ScaleUniqueness.homogeneous_zero
      (PDELibNextR12.ScaleSource.z_pos hT).ne' D ?_ B Z t ht
    intro s hs
    convert DD s hs using 1
    norm_num
  by_cases hn1 : n=1
  · subst n
    apply TranslationUniqueness.homogeneous_zero D ?_ B Z t ht
    intro s hs
    simpa only [Nat.cast_one,one_pow] using DD s hs
  have hn2 : 2≤n := by omega
  have hnR : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  exact HighUniqueness.bounded_homogeneous_zero hnR D DD B Z ht

/-- Compactness supplies boundedness directly from the genuine classical
regularity. No physical or modal bound is an additional hypothesis. -/
theorem classical_coefficients_zero {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (htrace : ∀x∈Metric.sphere ξ (δ*Real.exp T), u x=0)
    (hPDE : ∀t≤T, ∀θ, Laplacian.laplacian u (point δ ξ t θ)+
      Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ (point δ ξ t θ))*
        u (point δ ξ t θ)=0) :
    ∀b n t, t≤T → coefficient δ ξ u b n t=0 := by
  obtain ⟨M,hb⟩ := exists_closedBall_bound ξ (δ*Real.exp T) hu.continuous
  exact all_coefficients_zero hδ hT ξ hu hb htrace hPDE

/-- The same conclusion follows directly from a physical PDE on the closed
disk; its restrictions to logarithmic circles are proved geometrically. -/
theorem closedBall_coefficients_zero {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (htrace : ∀x∈Metric.sphere ξ (δ*Real.exp T), u x=0)
    (hPDE : ∀x∈Metric.closedBall ξ (δ*Real.exp T), Laplacian.laplacian u x+
      Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)*u x=0) :
    ∀b n t, t≤T → coefficient δ ξ u b n t=0 := by
  apply classical_coefficients_zero hδ hT ξ hu htrace
  intro t ht θ
  exact hPDE _ (point_mem_closedBall hδ ξ θ ht)

end PDELibNextR19.ClassicKernelModes
