import PDELibNextR38.Bubble.DetunedEstimates
import PDELibNextR37.Bubble.InteriorGeometry
import PDELibNextR46.Bubble.PhysicalUniqueness
import PDELibNextR53.Bubble.SelectedPairing

/-!
# Actual correction-dependent source is quadratic in the bubble scale

Original private PDELib R54 proofs by OpenAI Codex (contributor nonlinear_r54).
The source is the original detuned nonlinear correction source. Its difference
from the zero-correction source is estimated in the original cubic weighted
source norm. The geometric coefficients are obtained from the real compact
domain and the actual projection estimates; no target source bound is assumed.
This does not estimate the entire bare defect by O(scale squared), compute a
Robin leading term, or eliminate any multiplier. Preserve inherited PDELib,
Mathlib and DifferentialGeometry author/license notices. Personal research
only; no publication or external transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR54.NonlinearSourceBound
open PDELibNextR7.MovingProjection
open PDELibNextR8.WeightedSource (residualConstant_nonneg)
open PDELibNextR36.SourceNorm
open PDELibNextR38.DetunedData
open PDELibNextR38.DetunedEstimates
open PDELibNextR37.InteriorGeometry
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR46.SelectedFamily

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

/-- Explicit constant for the actual source difference, not the whole source. -/
def quadraticConstant (q K : ℝ) : ℝ := q*K+(8+q)*Real.exp 1*K^2

theorem quadraticConstant_nonneg {q K : ℝ} (hq : 0≤q) (hK : 0≤K) :
    0≤quadraticConstant q K := by unfold quadraticConstant; positivity

/-- Actual projected coefficients and the actual exponential remainder give
an O(scale squared) difference from the zero-correction source. -/
theorem source_difference_bound (D : Domain) {δ d R r M K σ : ℝ} {ξ : ℂ}
    (hδ : 0<δ) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d ξ) (houter : ∀x∈frontier D.region,‖x-ξ‖≤R)
    (hball : closedBall ξ r⊆D.region) (hM : 0≤M) (hK : 0≤K)
    (hδ1 : δ≤1) (hMδ : M*δ≤1) (hKδ : K*δ≤1) (hσ : |σ|≤M*δ)
    (u : C(closure D.region,ℝ)) (hu : ‖u‖≤K*δ) :
    sourceNorm D hδ ξ (source D hδ hd hsep σ u-source D hδ hd hsep σ 0) ≤
      quadraticConstant (detunedConstant (residualConstant d R r) M) K*δ^2 := by
  let q := detunedConstant (residualConstant d R r) M
  have hq : 0≤q := detunedConstant_nonneg (residualConstant_nonneg d R r hd hr) hM
  have hs : δ^2≤1 := by nlinarith
  have hE := defect_sourceNorm_small D hδ hs hd hr hsep houter hball hM hδ1 hMδ hσ
  have hA := coefficient_sourceNorm_small D hδ hs hd hr hsep houter hball hM hδ1 hMδ hσ
  have hA' : sourceNorm D hδ ξ (coefficientMap D hδ hd hsep σ)≤8+q := by
    apply hA.trans
    change 8+q*δ≤8+q
    nlinarith
  have H := PDELibNextR37.ClosedExponential.source_difference_of_bounds D hδ ξ
    (defectMap D hδ hd hsep σ) (coefficientMap D hδ hd hsep σ)
    hE hA' (mul_nonneg hK hδ.le) hKδ u 0 hu (by simpa using mul_nonneg hK hδ.le)
  have H' : sourceNorm D hδ ξ (source D hδ hd hsep σ u-source D hδ hd hsep σ 0) ≤
      (q*δ+(8+q)*Real.exp 1*(K*δ))*‖u‖ := by
    simpa only [sub_zero,source] using H
  calc
    _ ≤ (q*δ+(8+q)*Real.exp 1*(K*δ))*‖u‖ := H'
    _ ≤ (q*δ+(8+q)*Real.exp 1*(K*δ))*(K*δ) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by change _ = quadraticConstant q K*δ^2; unfold quadraticConstant; ring

/-- Uniform moving-centre bound, with the coefficient obtained from actual
compact-domain projection geometry. No projection/source norm is an input. -/
theorem exists_uniform_source_difference_bound (D : Domain) {ρ M K : ℝ}
    (hρ : 0<ρ) (hM : 0≤M) (hK : 0≤K) :
    ∃ C : ℝ, 0≤C ∧ ∀ (δ : ℝ) (hδ : 0<δ) (ξ : ℂ),
      δ≤1 → M*δ≤1 → K*δ≤1 → ∀ (hinside : ball ξ ρ⊆D.region) (σ : ℝ),
      |σ|≤M*δ → ∀ u : C(closure D.region,ℝ), ‖u‖≤K*δ →
      sourceNorm D hδ ξ
        (source D hδ hρ (separated D hinside) σ u-
          source D hδ hρ (separated D hinside) σ 0)≤C*δ^2 := by
  obtain ⟨R,_hR,hgeom⟩ := uniform_projection_geometry D hρ
  let q := detunedConstant (residualConstant ρ R (ρ/2)) M
  refine ⟨quadraticConstant q K,quadraticConstant_nonneg
    (detunedConstant_nonneg (residualConstant_nonneg ρ R (ρ/2) hρ (by positivity)) hM) hK,?_⟩
  intro δ hδ ξ hδ1 hMδ hKδ hinside σ hσ u hu
  obtain ⟨_hs,hball,houter⟩ := hgeom ξ hinside
  exact source_difference_bound D hδ hρ (by positivity) (separated D hinside)
    houter hball hM hK hδ1 hMδ hKδ hσ u hu

/-- The original physical load band, rather than an assumed detuning bound,
supplies the logarithm used by the actual reduced source. -/
theorem exists_uniform_physical_source_difference_bound (D : Domain) {ρ M K : ℝ}
    (hρ : 0<ρ) (hM : 0≤M) (hK : 0≤K) :
    ∃ C : ℝ, 0≤C ∧ ∀ (δ₀ : ℝ) (p : Parameter D)
      (hp : p∈AdmissibleSet D ρ M δ₀),
      p.1.val.val.1≤1 → M*p.1.val.val.1≤1 → K*p.1.val.val.1≤1 →
      ∀ u : C(closure D.region,ℝ), ‖u‖≤K*p.1.val.val.1 →
      sourceNorm D p.1.val.property p.1.val.val.2
        (source D p.1.val.property hρ (separated D hp.2.1)
          (PDELibNextR53.SelectedPairing.detuning D p) u-
          source D p.1.val.property hρ (separated D hp.2.1)
            (PDELibNextR53.SelectedPairing.detuning D p) 0)≤C*p.1.val.val.1^2 := by
  obtain ⟨C,hC,H⟩ := exists_uniform_source_difference_bound D hρ hM hK
  refine ⟨C,hC,?_⟩
  intro δ₀ p hp hδ1 hMδ hKδ u hu
  exact H p.1.val.val.1 p.1.val.property p.1.val.val.2 hδ1 hMδ hKδ hp.2.1 _
    (PDELibNextR46.PhysicalUniqueness.logLoad_bound D hp).le u hu

/-- Specialization to the unchanged actual selected family. Its O(scale)
correction estimate is inherited from HasFamily; the quadratic source estimate
is derived here, with no target norm or limit provided by the caller. -/
theorem exists_selected_source_difference_bound (D : Domain) {ρ M K δ₀ : ℝ}
    (hρ : 0<ρ) (hM : 0≤M) (hK : 0≤K)
    {s : Parameter D→State D} (hf : HasFamily D ρ M K δ₀ s) :
    ∃ C : ℝ, 0≤C ∧ ∀ (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀),
      p.1.val.val.1≤1 → M*p.1.val.val.1≤1 → K*p.1.val.val.1≤1 →
      sourceNorm D p.1.val.property p.1.val.val.2
        (source D p.1.val.property hρ (separated D hp.2.1)
          (PDELibNextR53.SelectedPairing.detuning D p) ((s p).1:C(closure D.region,ℝ))-
          source D p.1.val.property hρ (separated D hp.2.1)
            (PDELibNextR53.SelectedPairing.detuning D p) 0)≤C*p.1.val.val.1^2 := by
  obtain ⟨C,hC,H⟩ := exists_uniform_physical_source_difference_bound D hρ hM hK
  refine ⟨C,hC,?_⟩
  intro p hp hδ1 hMδ hKδ
  apply H δ₀ p hp hδ1 hMδ hKδ
  change ‖(s p).1‖≤K*p.1.val.val.1
  linarith [(hf p hp).2.1,norm_nonneg (s p).2]

end PDELibNextR54.NonlinearSourceBound
