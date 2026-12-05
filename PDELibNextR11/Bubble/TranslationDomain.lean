import PDELibNextR11.Bubble.TranslationPhysical
import PDELibNextR8.Bubble.LocalFourierSource

/-!
# The sharp translation estimate for the actual domain-defined PDE source

Original private PDELib proofs, 2026. This file connects the newly proved
physical-profile inverse estimate to the same weighted source on an arbitrary
admissible PDE domain. Tietze extension is only used on a contained closed ball;
the actual channel equation retains the original domain's angular integral.
No source cancellation, inner vanishing, unknown inverse, or logarithmic loss
is introduced. This is still one augmented channel, not the full PDE inverse.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibNextR11.TranslationDomain
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR7.TranslationCutoff (source)
open PDELibNextR8 FourierSource LocalFourierSource
open PDELibNextR9.OrthogonalKernel (pairing)
open PDELibNextR9.OrthogonalInverse
open PDELibNextR11.TranslationPhysical

/-- One actual angular coefficient of the domain-defined weighted source. -/
def data (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (k : ℝ → ℝ) : ℝ → ℝ :=
  angularSource δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball) k

def solution (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (T : ℝ) (k : ℝ → ℝ) : ℝ → ℝ := projected T (data D hδ ξ S hball k)

def multiplier (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (T : ℝ) (k : ℝ → ℝ) : ℝ := coefficient T (data D hδ ξ S hball k)

theorem data_continuous (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    {k : ℝ → ℝ} (hk : Continuous k) : Continuous (data D hδ ξ S hball k) :=
  angularSource_continuous δ ξ (extension D (sq_pos_of_pos hδ) ξ S hball).continuous hk

/-- The Tietze representative's coefficient is exactly that of the original PDE
source at every allowed physical circle. -/
theorem data_agrees (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) (k : ℝ → ℝ) :
    data D hδ ξ S hball k t=
      angularSource δ ξ (physicalData D (δ^2) ξ S) k t :=
  angular_agrees D hδ ξ S hball hr ht k

/-- A uniform physical-source bound for the ACTUAL solution-orthogonal inverse.
The constant does not depend on outer radius, scale, centre, domain, or source. -/
theorem solution_bound (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : 1≤T) (ht : t≤T) {k : ℝ → ℝ}
    (hk : Continuous k) (hk1 : ∀θ∈Icc (0:ℝ) (2*Real.pi), |k θ|≤1) :
    |solution D hδ ξ S hball T k t|≤(2*physicalConstant)*‖S‖ := by
  exact (uniform_profile_bound hT ht (by positivity)
    (data_continuous D hδ ξ S hball hk)
    (fun s hs => angular_bound D hδ ξ S hball hr hs k hk1)).trans_eq (by ring)

theorem multiplier_bound (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (hT : 1≤T) {k : ℝ → ℝ}
    (hk : Continuous k) (hk1 : ∀θ∈Icc (0:ℝ) (2*Real.pi), |k θ|≤1) :
    |multiplier D hδ ξ S hball T k|≤
      (4*PDELibNextR10.OrthogonalUniform.responseConstant)*‖S‖ := by
  exact (multiplier_profile_bound hT (by positivity)
    (data_continuous D hδ ξ S hball hk)
    (fun s hs => angular_bound D hδ ξ S hball hr hs k hk1)).trans_eq (by ring)

/-- Actual channel PDE with the original domain source, not the chosen extension
outside its guaranteed agreement region. -/
theorem solution_equation (D : Domain) {δ r T t : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) (ht : t≤T) {k : ℝ → ℝ} (hk : Continuous k) :
    deriv (deriv (solution D hδ ξ S hball T k)) t+
      (2*PDELibBubble.Jacobi.p t-1)*solution D hδ ξ S hball T k t=
      angularSource δ ξ (physicalData D (δ^2) ξ S) k t-
        multiplier D hδ ξ S hball T k*source t := by
  have H := right_inverse T t (data_continuous D hδ ξ S hball hk)
  rw [data_agrees D hδ ξ S hball hr ht k] at H
  exact H

theorem solution_trace (D : Domain) {δ r : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (T : ℝ) (k : ℝ → ℝ) : solution D hδ ξ S hball T k T=0 := trace T _

theorem solution_orthogonal (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hT : 1≤T) {k : ℝ → ℝ} (hk : Continuous k) :
    pairing (solution D hδ ξ S hball T k)=0 :=
  PDELibNextR9.OrthogonalInverse.solution_orthogonal hT (data_continuous D hδ ξ S hball hk)

theorem solution_inner_limit (D : Domain) {δ r T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (S : WeightedSource.Space D) (hball : Metric.closedBall ξ r ⊆ D.region)
    (hr : δ*Real.exp T≤r) {k : ℝ → ℝ} (hk : Continuous k)
    (hk1 : ∀θ∈Icc (0:ℝ) (2*Real.pi), |k θ|≤1) :
    Tendsto (solution D hδ ξ S hball T k) atBot (𝓝 0) :=
  projected_tendsto_zero (data_continuous D hδ ξ S hball hk)
    (LocalFourierSource.angular_integrable D hδ ξ S hball hr hk hk1)

end PDELibNextR11.TranslationDomain
