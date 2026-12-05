import PDELibNextR20.Bubble.LocalDiskCompleteness
import PDELibNextR20.Bubble.LocalFourierCalculus
import PDELibNextR20.Bubble.ModalInterior

/-!
# Actual Dirichlet uniqueness with regularity only on the physical disk

Original private PDELib R20 proofs by OpenAI Codex, 2026. An actual function
continuous on the closed disk and real C² only in the open disk satisfies the
derived Fourier equations there. Interior modal uniqueness with a continuous
outer trace, genuine Fourier completeness and centre continuity yield physical
uniqueness. Neither a global C² extension, endpoint derivative, modal equation,
representation, nor a priori bound is assumed. Reuses Mathlib and inherited
PDELib authorship. Private research use; no external publication/transmission.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR20.LocalDiskUniqueness
open PDELibNextR7.MovingProjection
open PDELibNextR19.ClassicalFourier
open PDELibNextR19.ClassicalFourierBounds
open PDELibBubble.Jacobi (p)

/-- Actual local PDE and physical trace force all genuine angular coefficients
to vanish; compactness supplies their bound and no endpoint derivative is used. -/
theorem coefficients_zero {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    {u : ℂ → ℝ} (cu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (hu : ContDiffOn ℝ 2 u (ball ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), u x=0)
    (hPDE : ∀x∈ball ξ (δ*Real.exp T), Laplacian.laplacian u x+
      Real.exp (wholeBubble (δ^2) ξ x)*u x=0) :
    ∀b n t, t≤T → coefficient δ ξ u b n t=0 := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall ξ (δ*Real.exp T)).exists_bound_of_continuousOn cu
  have hb : ∀x∈closedBall ξ (δ*Real.exp T), |u x|≤M :=
    fun x hx => by simpa only [Real.norm_eq_abs] using hM x hx
  intro b n t ht
  have C := ContinuousDiskExtension.coefficient_continuousOn hδ ξ cu b n
  have D (s : ℝ) (hs : s<T) := LocalFourierCalculus.coefficient_hasDerivAt hδ ξ hs hu b n
  have DD (s : ℝ) (hs : s<T) : HasDerivAt (deriv (coefficient δ ξ u b n))
      (((n:ℝ)^2-2*p s)*coefficient δ ξ u b n s) s := by
    simpa [PDELibNextR8.FourierSource.angularSource] using
      LocalFourierCalculus.coefficient_equation_on_ball (F := fun _ => 0) hδ ξ hs hu b n hPDE
  have B (s : ℝ) (hs : s≤T) := coefficient_bound hδ ξ hb b n hs
  have Z := coefficient_trace hδ ξ htrace b n
  by_cases hn0 : n=0
  · subst n
    apply ModalInterior.scale_zero (PDELibNextR12.ScaleSource.z_pos hT).ne' C D ?_ B Z t ht
    intro s hs
    convert DD s hs using 1
    norm_num
  by_cases hn1 : n=1
  · subst n
    apply ModalInterior.translation_zero C D ?_ B Z t ht
    intro s hs
    simpa only [Nat.cast_one,one_pow] using DD s hs
  have hnR : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  exact ModalInterior.high_zero hnR C D DD B Z t ht

/-- The original homogeneous PDE and zero trace determine the zero solution
in the actual closed disk, with C² required only in its interior. -/
theorem zero {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    {u : ℂ → ℝ} (cu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (hu : ContDiffOn ℝ 2 u (ball ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), u x=0)
    (hPDE : ∀x∈ball ξ (δ*Real.exp T), Laplacian.laplacian u x+
      Real.exp (wholeBubble (δ^2) ξ x)*u x=0) :
    ∀x∈closedBall ξ (δ*Real.exp T), u x=0 :=
  zero_of_coefficients hδ ξ cu (coefficients_zero hδ hT ξ cu hu htrace hPDE)

/-- Two actual local classical solutions with the same source and boundary
trace coincide. No regularity or equation outside the physical disk is imposed. -/
theorem same_source {δ T : ℝ} (hδ : 0<δ) (hT : 0<T) (ξ : ℂ)
    {u v F : ℂ → ℝ}
    (cu : ContinuousOn u (closedBall ξ (δ*Real.exp T)))
    (cv : ContinuousOn v (closedBall ξ (δ*Real.exp T)))
    (hu : ContDiffOn ℝ 2 u (ball ξ (δ*Real.exp T)))
    (hv : ContDiffOn ℝ 2 v (ball ξ (δ*Real.exp T)))
    (htrace : ∀x∈sphere ξ (δ*Real.exp T), u x=v x)
    (huPDE : ∀x∈ball ξ (δ*Real.exp T), Laplacian.laplacian u x+
      Real.exp (wholeBubble (δ^2) ξ x)*u x=F x)
    (hvPDE : ∀x∈ball ξ (δ*Real.exp T), Laplacian.laplacian v x+
      Real.exp (wholeBubble (δ^2) ξ x)*v x=F x) :
    ∀x∈closedBall ξ (δ*Real.exp T), u x=v x := by
  have H := zero hδ hT ξ (cu.sub cv) (hu.sub hv)
    (fun x hx => sub_eq_zero.mpr (htrace x hx)) (fun x hx => by
      change Laplacian.laplacian (u-v) x+Real.exp (wholeBubble (δ^2) ξ x)*(u x-v x)=0
      rw [(hu.contDiffAt (isOpen_ball.mem_nhds hx)).laplacian_sub
        (hv.contDiffAt (isOpen_ball.mem_nhds hx))]
      linear_combination huPDE x hx-hvPDE x hx)
  intro x hx
  exact sub_eq_zero.mp (H x hx)

end PDELibNextR20.LocalDiskUniqueness
