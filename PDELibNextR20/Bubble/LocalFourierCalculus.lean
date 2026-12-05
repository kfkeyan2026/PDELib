import PDELibNextR20.Bubble.LocalFourierExtension

/-!
# Actual Fourier equations for functions C² only inside the physical disk

Original private PDELib R20 proofs by OpenAI Codex, 2026. Local smooth bump
extensions and equality of germs transfer the already proved R19 actual
integral differentiation and physical PDE formula. The derivative is the
actual `deriv` of the coefficient, and the PDE is supplied only at actual
interior physical points. No global C² extension or coefficient ODE is assumed.
Mathlib and inherited PDELib authors are acknowledged. Private research use;
no external publication or transmission.
-/
noncomputable section
open Real Set Metric Filter Topology
namespace PDELibNextR20.LocalFourierCalculus
open PDELibNextR13.PolarDifferential
open PDELibNextR19.ClassicalFourier
open LocalFourierExtension

/-- The local C² hypothesis produces an actual global extension around the
entire interior circle, with a uniform radial neighborhood. -/
theorem exists_circle_extension {δ T t : ℝ} (hδ : 0<δ) (ξ : ℂ) (ht : t<T)
    {u : ℂ → ℝ} (hu : ContDiffOn ℝ 2 u (ball ξ (δ*Real.exp T))) :
    ∃r : ℝ, δ*Real.exp t<r ∧ r<δ*Real.exp T ∧
      ∃g : ℂ → ℝ, ContDiff ℝ 2 g ∧ EqOn g u (ball ξ r) := by
  let r := (δ*Real.exp t+δ*Real.exp T)/2
  have H : δ*Real.exp t<δ*Real.exp T :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ht) hδ
  have hr : 0<r := by dsimp [r]; positivity
  have htr : δ*Real.exp t<r := by dsimp [r]; linarith
  have hrR : r<δ*Real.exp T := by dsimp [r]; linarith
  obtain ⟨g,hg,heq⟩ := exists_extension hr hrR hu
  exact ⟨r,htr,hrR,g,hg,heq⟩

/-- First differentiability of the actual coefficient needs C² only in the
physical open disk; no derivative at the outer boundary is asserted. -/
theorem coefficient_hasDerivAt {δ T t : ℝ} (hδ : 0<δ) (ξ : ℂ) (ht : t<T)
    {u : ℂ → ℝ} (hu : ContDiffOn ℝ 2 u (ball ξ (δ*Real.exp T)))
    (b : Bool) (n : ℕ) :
    HasDerivAt (coefficient δ ξ u b n) (deriv (coefficient δ ξ u b n) t) t := by
  obtain ⟨r,htr,_,g,hg,heq⟩ := exists_circle_extension hδ ξ ht hu
  have E := coefficient_eventuallyEq hδ ξ heq htr b n
  have D := (PDELibNextR19.ClassicalFourier.coefficient_hasDerivAt δ ξ hg b n t).congr_of_eventuallyEq E.symm
  exact D.congr_deriv D.deriv.symm

/-- The actual physical equation yields the true second coefficient derivative
at an interior radius. The caller supplies neither an extension nor a mode ODE. -/
theorem coefficient_second_hasDerivAt {δ T t : ℝ} (hδ : 0<δ) (ξ : ℂ) (ht : t<T)
    {u F : ℂ → ℝ} (hu : ContDiffOn ℝ 2 u (ball ξ (δ*Real.exp T)))
    (b : Bool) (n : ℕ)
    (hPDE : ∀θ, Laplacian.laplacian u (point δ ξ t θ)+
      Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ (point δ ξ t θ))*
        u (point δ ξ t θ)=F (point δ ξ t θ)) :
    HasDerivAt (deriv (coefficient δ ξ u b n))
      (((n:ℝ)^2-2*PDELibBubble.Jacobi.p t)*coefficient δ ξ u b n t+
        PDELibNextR8.FourierSource.angularSource δ ξ F
          (PDELibNextR19.ClassicalFourierCalculus.trig b n) t) t := by
  obtain ⟨r,htr,_,g,hg,heq⟩ := exists_circle_extension hδ ξ ht hu
  have E := coefficient_eventuallyEq hδ ξ heq htr b n
  have P : ∀θ, Laplacian.laplacian g (point δ ξ t θ)+
      Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ (point δ ξ t θ))*
        g (point δ ξ t θ)=F (point δ ξ t θ) := by
    intro θ
    have hx : point δ ξ t θ∈ball ξ r := by
      rw [point_eq_circlePoint,mem_ball,dist_eq_norm,
        PDELibNextR8.FourierSource.circle_distance hδ]
      exact htr
    have G := germ_of_eqOn_ball heq hx
    rw [(InnerProductSpace.laplacian_congr_nhds G).self_of_nhds,heq hx]
    exact hPDE θ
  have Dg : deriv (coefficient δ ξ g b n)=coefficientD δ ξ g b n :=
    funext fun s => (PDELibNextR19.ClassicalFourier.coefficient_hasDerivAt δ ξ hg b n s).deriv
  have DD := PDELibNextR19.ClassicalFourier.coefficientD_hasDerivAt δ ξ hg b n t
  rw [←Dg,PDELibNextR19.ClassicalFourier.coefficient_equation hδ ξ hg b n t P] at DD
  have H := DD.congr_of_eventuallyEq E.deriv.symm
  simpa only [E.self_of_nhds] using H

/-- Open-disk PDE wrapper, still with no assumptions outside the physical disk. -/
theorem coefficient_equation_on_ball {δ T t : ℝ} (hδ : 0<δ) (ξ : ℂ) (ht : t<T)
    {u F : ℂ → ℝ} (hu : ContDiffOn ℝ 2 u (ball ξ (δ*Real.exp T)))
    (b : Bool) (n : ℕ)
    (hPDE : ∀x∈ball ξ (δ*Real.exp T), Laplacian.laplacian u x+
      Real.exp (PDELibNextR7.MovingProjection.wholeBubble (δ^2) ξ x)*u x=F x) :
    HasDerivAt (deriv (coefficient δ ξ u b n))
      (((n:ℝ)^2-2*PDELibBubble.Jacobi.p t)*coefficient δ ξ u b n t+
        PDELibNextR8.FourierSource.angularSource δ ξ F
          (PDELibNextR19.ClassicalFourierCalculus.trig b n) t) t :=
  coefficient_second_hasDerivAt hδ ξ ht hu b n
    (fun θ => hPDE _ (point_mem_ball hδ ξ ht θ))

end PDELibNextR20.LocalFourierCalculus
