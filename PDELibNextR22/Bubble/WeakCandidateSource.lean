import PDELibNextR22.Bubble.WeakCandidate
import PDELibNextR18.Bubble.NonlinearCorrection
import PDELibNextR8.Bubble.LocalFourierSource

/-!
# Physical nonlinear loads of arbitrary continuous disk candidates

Original private PDELib R22 implementation by OpenAI Codex /candidate_r22.
The actual coordinate comes from WeakCandidate.dirichlet and the proved R18
zero extension. The weighted nonlinear source is the existing R18 source;
its decode is the physical exponential remainder of the original candidate
on every point of the closed disk. No fixed-point equation, inverse formula,
or assumed source representation occurs in these statements. The actual
physical absolute-value bound yields the radius bound in the normed source
space. All inherited authorship and private research-use notices remain.
-/
noncomputable section
open Real Set Metric
namespace PDELibNextR22.WeakCandidate
open PDELibNextR7.MovingProjection
open PDELibNextR7.Nonlinear.Exponential
open PDELibNextR8 WeightedSource LocalFourierSource
open PDELibNextR18

/-- The advertised physical small ball is the actual coordinate small ball. -/
theorem coordinate_radius (D : Domain) (δ T : ℝ) (ξ : ℂ) {w : ℂ → ℝ}
    (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀ x∈sphere ξ (δ*Real.exp T), w x=0)
    (hsmall : ∀ x∈closedBall ξ (δ*Real.exp T), |w x|≤NonlinearCorrection.radius) :
    ‖coordinate D δ T ξ hw htrace‖≤NonlinearCorrection.radius :=
  coordinate_norm_le D δ T ξ hw htrace NonlinearCorrection.radius_pos.le
    (fun x hx => by simpa only [Real.norm_eq_abs] using hsmall x hx)

/-- Decode the actual adjusted source on the actual disk, without a PDE or
fixed-point hypothesis on the original physical candidate. -/
theorem source_decode_on (D : Domain) {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {w : ℂ → ℝ} (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀ x∈sphere ξ (δ*Real.exp T), w x=0)
    (S : Space D) (hcoord : ‖coordinate D δ T ξ hw htrace‖≤1)
    (x : D.region) (hx : (x:ℂ)∈closedBall ξ (δ*Real.exp T)) :
    decode D (δ^2) ξ
        (NonlinearCorrection.source D hδ ξ S (coordinate D δ T ξ hw htrace) hcoord) x=
      decode D (δ^2) ξ S x-Real.exp (wholeBubble (δ^2) ξ x)*remainder (w x) := by
  rw [NonlinearCorrection.source_decode,coordinate_on D δ T ξ hw htrace x hx]
  rfl

/-- The source used by the inverse has exactly the original physical load
minus the true exponential remainder, including points on the outer circle. -/
theorem source_physical_on (D : Domain) {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {w : ℂ → ℝ} (hw : ContinuousOn w (closedBall ξ (δ*Real.exp T)))
    (htrace : ∀ x∈sphere ξ (δ*Real.exp T), w x=0)
    (S : Space D) (hcoord : ‖coordinate D δ T ξ hw htrace‖≤1)
    (hball : closedBall ξ (δ*Real.exp T)⊆D.region)
    {x : ℂ} (hx : x∈closedBall ξ (δ*Real.exp T)) :
    physicalData D (δ^2) ξ
        (NonlinearCorrection.source D hδ ξ S (coordinate D δ T ξ hw htrace) hcoord) x=
      physicalData D (δ^2) ξ S x-Real.exp (wholeBubble (δ^2) ξ x)*remainder (w x) := by
  rw [physicalData_inside D (δ^2) ξ _ (hball hx),
    physicalData_inside D (δ^2) ξ S (hball hx)]
  exact source_decode_on D hδ ξ hw htrace S hcoord ⟨x,hball hx⟩ hx

end PDELibNextR22.WeakCandidate
