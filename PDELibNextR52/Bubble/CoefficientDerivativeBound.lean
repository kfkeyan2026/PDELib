import PDELibNextR52.Bubble.BackgroundDerivativeBound
import PDELibNextR52.Bubble.DensityDerivativeBound
import PDELibNextR50.Bubble.PhysicalDerivative
import PDELibNextR38.Bubble.DetunedEstimates
import PDELibNextR39.Bubble.DetunedDerivativeBounds
import PDELibNextR46.Bubble.SourceBridge

/-!
# Actual coefficient and density derivative sources in the original weight

Original private PDELib R52 proofs by OpenAI Codex (contributor forcing_r52).
The coefficient chain rule is the genuine physical exponential and fixed
Poisson background. The physical load derivative carries the reciprocal load;
it is not replaced by the logarithmic direction. Uniform bounds below are
proved from the actual matching window and original projected coefficients.
Retain inherited PDELib, Mathlib and DifferentialGeometry authors and license
notices. Personal research only; no publication or external transmission.
-/
noncomputable section
open Set Metric
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR52.CoefficientDerivativeBound
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR36.SourceNorm
open PDELibNextR38.DetunedStability (expMap)
open PDELibNextR49.GeometryChart (Coordinates)
open PDELibNextR49.ResidualDerivative (densityMap coefficientMap)
open PDELibNextR50.PhysicalDerivative (backgroundDerivative)
open PDELibNextR40R.PhysicalLoadCalculus (logLoad)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- The real remaining correction source, without moving source modes. -/
def derivativeSource (D : Domain) (q : Coordinates) (u : zeroTrace D) (h : Coordinates) :
    C(closure D.region,ℝ) :=
  (fderiv ℝ (coefficientMap D) q h)*expMap D (u:C(closure D.region,ℝ)) -
    fderiv ℝ (densityMap D) q h

/-- Geometry and positive physical-load directions have different scale factors. -/
def directionSize (q h : Coordinates) : ℝ := ‖h.1‖/q.1.1+|h.2|/q.2

theorem directionSize_nonneg (q h : Coordinates) (hq : 0<q.1.1) (hℓ : 0<q.2) :
    0≤directionSize q h := by unfold directionSize; positivity

/-- Exact physical-load chain rule, before any estimate or family selection. -/
theorem derivativeSource_eq (D : Domain) (q : Coordinates) (hq : 0<q.1.1)
    (hℓ : q.2≠0) (u : zeroTrace D) (h : Coordinates) :
    derivativeSource D q u h =
      (h.2/q.2) • (coefficientMap D q*expMap D (u:C(closure D.region,ℝ))) +
      (coefficientMap D q*expMap D (u:C(closure D.region,ℝ)))*
        (backgroundDerivative D q h:C(closure D.region,ℝ)) -
      fderiv ℝ (densityMap D) q h := by
  rw [derivativeSource,PDELibNextR50.PhysicalDerivative.coefficient_derivative_mul_exp D hq,
    PDELibNextR50.PhysicalDerivative.coefficient_mul_exp]
  congr 2
  rw [smul_smul,div_mul_cancel₀ _ hℓ]

/-- A direct norm estimate of the actual chain rule. All three terms are retained. -/
theorem derivativeSource_norm_le (D : Domain) (q : Coordinates) (hq : 0<q.1.1)
    (hℓ : 0<q.2) (u : zeroTrace D) (h : Coordinates) :
    sourceNorm D hq q.1.2 (derivativeSource D q u h)≤
      (|h.2|/q.2)*sourceNorm D hq q.1.2
        (coefficientMap D q*expMap D (u:C(closure D.region,ℝ))) +
      sourceNorm D hq q.1.2 (coefficientMap D q*expMap D (u:C(closure D.region,ℝ)))*
        ‖backgroundDerivative D q h‖ +
      sourceNorm D hq q.1.2 (fderiv ℝ (densityMap D) q h) := by
  rw [derivativeSource_eq D q hq hℓ.ne']
  apply (PDELibNextR37.ClosedExponential.sourceNorm_sub_le D hq q.1.2 _ _).trans
  apply add_le_add _ le_rfl
  apply (sourceNorm_add_le D hq q.1.2 _ _).trans
  rw [sourceNorm_smul,abs_div,abs_of_pos hℓ]
  exact add_le_add le_rfl (PDELibNextR37.ClosedExponential.sourceNorm_mul_le D hq q.1.2 _ _)

/-- The old detuned coefficient and actual physical coefficient are identical. -/
theorem coefficient_eq_detuned (D : Domain) (q : Coordinates) {d : ℝ}
    (hq : 0<q.1.1) (hd : 0<d) (hsep : Separated D d q.1.2) (hℓ : 0<q.2) :
    coefficientMap D q = PDELibNextR38.DetunedData.coefficientMap D hq hd hsep
      (logLoad (matchingLoad D (q.1.1^2) q.1.2) q.2) := by
  ext x
  change PDELibNextR45.PhysicalCoefficients.coefficient D q.1 q.2 x=_
  rw [PDELibNextR45.PhysicalCoefficients.coefficient_apply D hq hd hsep,
    PDELibNextR38.DetunedData.coefficientMap_apply,
    PDELibNextR46.SourceBridge.load_logLoad D hq q.1.2 hℓ]

/-- Actual coefficient bound on the closed physical logarithmic matching window. -/
theorem physicalField_sourceNorm_bound (D : Domain) (q : Coordinates) {d R r M : ℝ}
    (hq : 0<q.1.1) (hδle : q.1.1≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d q.1.2) (houter : ∀x∈frontier D.region,‖x-q.1.2‖≤R)
    (hball : closedBall q.1.2 r⊆D.region) (hM : 0≤M) (hMδ : M*q.1.1≤1)
    (hℓ : 0<q.2)
    (hσ : |logLoad (matchingLoad D (q.1.1^2) q.1.2) q.2|≤M*q.1.1)
    (u : zeroTrace D) (hu : ‖u‖≤1) :
    sourceNorm D hq q.1.2 (coefficientMap D q*expMap D (u:C(closure D.region,ℝ)))≤
      (8+PDELibNextR38.DetunedEstimates.detunedConstant
        (residualConstant d R r) M)*Real.exp 1 := by
  have hδ1 : q.1.1^2≤1 := by nlinarith
  have hA := PDELibNextR38.DetunedEstimates.coefficient_sourceNorm_small D hq hδ1 hd hr
    hsep houter hball hM hδle hMδ hσ
  have hC := PDELibNextR38.DetunedEstimates.detunedConstant_nonneg
    (PDELibNextR8.WeightedSource.residualConstant_nonneg d R r hd hr) hM
  have hA' : sourceNorm D hq q.1.2 (PDELibNextR38.DetunedData.coefficientMap D hq hd hsep
      (logLoad (matchingLoad D (q.1.1^2) q.1.2) q.2))≤
      8+PDELibNextR38.DetunedEstimates.detunedConstant
        (residualConstant d R r) M :=
    hA.trans (by nlinarith)
  rw [coefficient_eq_detuned D q hq hd hsep hℓ]
  exact PDELibNextR39.DetunedDerivativeBounds.parameterField_sourceNorm_bound D hq hd hsep
    _ _ hA' hu

/-- A fixed actual domain and interior margin give a uniform weighted
physical Jacobi-potential bound on the matching window. -/
theorem exists_uniform_physicalField_bound (D : Domain) {ρ M : ℝ}
    (hρ : 0<ρ) (hM : 0≤M) :
    ∃ B : ℝ, 0<B ∧ ∀ (q : Coordinates) (hq : 0<q.1.1),
      q.1.1≤1 → M*q.1.1≤1 → ball q.1.2 ρ⊆D.region → 0<q.2 →
      |logLoad (matchingLoad D (q.1.1^2) q.1.2) q.2|≤M*q.1.1 →
      ∀ (u : zeroTrace D), ‖u‖≤1 →
      sourceNorm D hq q.1.2 (coefficientMap D q*expMap D (u:C(closure D.region,ℝ)))≤B := by
  obtain ⟨R,_hR,hgeom⟩ := PDELibNextR37.InteriorGeometry.uniform_projection_geometry D hρ
  let B := (8+PDELibNextR38.DetunedEstimates.detunedConstant
    (residualConstant ρ R (ρ/2)) M)*Real.exp 1
  have hB : 0<B := by
    have := PDELibNextR38.DetunedEstimates.detunedConstant_nonneg
      (PDELibNextR8.WeightedSource.residualConstant_nonneg ρ R (ρ/2) hρ (by positivity)) hM
    dsimp [B]
    positivity
  refine ⟨B,hB,?_⟩
  intro q hq hδ hMδ hi hℓ hσ u hu
  obtain ⟨hs,hb,ho⟩ := hgeom q.1.2 hi
  exact physicalField_sourceNorm_bound D q hq hδ hρ (by positivity) hs ho hb
    hM hMδ hℓ hσ u hu

/-- An explicit bound for the complete remaining coefficient-density source.
There is no assumption on a derivative or on the source to be estimated. -/
theorem derivativeSource_bound (D : Domain) (q : Coordinates) {d R r M : ℝ}
    (hq : 0<q.1.1) (hδle : q.1.1≤1) (hd : 0<d) (hr : 0<r)
    (hsep : Separated D d q.1.2) (houter : ∀x∈frontier D.region,‖x-q.1.2‖≤R)
    (hball : closedBall q.1.2 r⊆D.region) (hM : 0≤M) (hMδ : M*q.1.1≤1)
    (hℓ : 0<q.2)
    (hσ : |logLoad (matchingLoad D (q.1.1^2) q.1.2) q.2|≤M*q.1.1)
    (u : zeroTrace D) (hu : ‖u‖≤1) (h : Coordinates) :
    sourceNorm D hq q.1.2 (derivativeSource D q u h)≤
      (13*((8+PDELibNextR38.DetunedEstimates.detunedConstant
        (residualConstant d R r) M)*Real.exp 1)+32)*directionSize q h := by
  let B := (8+PDELibNextR38.DetunedEstimates.detunedConstant
    (residualConstant d R r) M)*Real.exp 1
  have hB : 0≤B := by
    have := PDELibNextR38.DetunedEstimates.detunedConstant_nonneg
      (PDELibNextR8.WeightedSource.residualConstant_nonneg d R r hd hr) hM
    dsimp [B]
    positivity
  have hV := physicalField_sourceNorm_bound D q hq hδle hd hr hsep houter hball
    hM hMδ hℓ hσ u hu
  have hP := BackgroundDerivativeBound.backgroundDerivative_bound D hq hd hsep h
  have hH := DensityDerivativeBound.densityMap_fderiv_weighted_bound D q hq h
  have hl : 0≤|h.2|/q.2 := div_nonneg (abs_nonneg _) hℓ.le
  have hg : 0≤‖h.1‖/q.1.1 := div_nonneg (norm_nonneg _) hq.le
  apply (derivativeSource_norm_le D q hq hℓ u h).trans
  calc
    _ ≤ (|h.2|/q.2)*B+B*((12/q.1.1)*‖h.1‖)+(32/q.1.1)*‖h.1‖ := by
      apply add_le_add _ hH
      apply add_le_add (mul_le_mul_of_nonneg_left hV hl)
      exact mul_le_mul hV hP (norm_nonneg _) hB
    _ = B*(|h.2|/q.2)+(12*B+32)*(‖h.1‖/q.1.1) := by ring
    _ ≤ (13*B+32)*directionSize q h := by
      unfold directionSize
      nlinarith [mul_nonneg hB hg,mul_nonneg hB hl]

/-- A constant fixed by the actual domain and interior margin controls all
positive scales in the original small logarithmic matching window. -/
theorem exists_uniform_derivativeSource_bound (D : Domain) {ρ M : ℝ}
    (hρ : 0<ρ) (hM : 0≤M) :
    ∃ C : ℝ, 0<C ∧ ∀ (q : Coordinates) (hq : 0<q.1.1),
      q.1.1≤1 → M*q.1.1≤1 → ball q.1.2 ρ⊆D.region → 0<q.2 →
      |logLoad (matchingLoad D (q.1.1^2) q.1.2) q.2|≤M*q.1.1 →
      ∀ (u : zeroTrace D), ‖u‖≤1 → ∀ h : Coordinates,
      sourceNorm D hq q.1.2 (derivativeSource D q u h)≤C*directionSize q h := by
  obtain ⟨R,_hR,hgeom⟩ := PDELibNextR37.InteriorGeometry.uniform_projection_geometry D hρ
  let B := (8+PDELibNextR38.DetunedEstimates.detunedConstant
    (residualConstant ρ R (ρ/2)) M)*Real.exp 1
  have hC : 0<13*B+32 := by
    have := PDELibNextR38.DetunedEstimates.detunedConstant_nonneg
      (PDELibNextR8.WeightedSource.residualConstant_nonneg ρ R (ρ/2) hρ (by positivity)) hM
    dsimp [B]
    positivity
  refine ⟨13*B+32,hC,?_⟩
  intro q hq hδ hMδ hi hℓ hσ u hu h
  obtain ⟨hs,hb,ho⟩ := hgeom q.1.2 hi
  exact derivativeSource_bound D q hq hδ hρ (by positivity) hs ho hb hM hMδ hℓ hσ u hu h

end PDELibNextR52.CoefficientDerivativeBound
