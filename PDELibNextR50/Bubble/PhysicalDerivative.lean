import PDELibNextR49.Bubble.SameFamilyResponse

/-!
# Actual physical coefficient and total-field derivatives

Original private PDELib R50 proofs by OpenAI Codex (contributor physical_r50).
The fixed genuine Poisson operator differentiates the original bubble
background. The coefficient chain rule is proved for the same physical
exponential, and the total derivative belongs to the fixed zero-trace space.
No assumed branch regularity is used: the selected-family statements apply
the verified R49 same-selection theorem. No uniform scale-zero estimate or
multiplier elimination is asserted. Retain inherited PDELib, Mathlib and
DifferentialGeometry sources, author and license notices. Personal research
only; no external publication or transmission.
-/
noncomputable section
open Set Metric
open scoped Topology
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR50.PhysicalDerivative
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace poissonZeroTrace)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR45.PhysicalCoefficients (background)
open PDELibNextR38.DetunedStability (expMap)
open PDELibNextR49.GeometryChart (Coordinates coordinates)
open PDELibNextR49.ResidualDerivative (densityMap coefficientMap)
open PDELibNextR49.CoefficientsC1 (backgroundZeroTrace total)
open PDELibNextR49.SelectedC1 (selectedCoordinates selectedTotalCoordinates)
open PDELibNextR49.SameFamilyResponse (response)
open PDELibNextR46.SelectedFamily (HasFamily AdmissibleSet)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- Actual derivative of the original zero-trace background in full coordinates. -/
def backgroundDerivative (D : Domain) (q : Coordinates) : Coordinates →L[ℝ] zeroTrace D :=
  (poissonZeroTrace D).comp (fderiv ℝ (densityMap D) q)

@[simp] theorem backgroundDerivative_apply (D : Domain) (q h : Coordinates) :
    backgroundDerivative D q h = poissonZeroTrace D (fderiv ℝ (densityMap D) q h) := rfl

theorem background_hasFDerivAt (D : Domain) {q : Coordinates} (hq : 0<q.1.1) :
    HasFDerivAt (fun r : Coordinates => backgroundZeroTrace D r.1)
      (backgroundDerivative D q) q := by
  have hh : HasFDerivAt (densityMap D) (fderiv ℝ (densityMap D) q) q :=
    (((PDELibNextR28.BubblePotentialParameters.potential_contDiffAt D 1 hq).comp q
      contDiffAt_fst).differentiableAt (by norm_num)).hasFDerivAt
  exact (poissonZeroTrace D).hasFDerivAt.comp q hh

/-- The actual derivative of the reconstructed field of the same selection. -/
def totalResponse (D : Domain) (s : PDELibNextR45.PhysicalEquation.Parameter D → State D)
    (p : PDELibNextR45.PhysicalEquation.Parameter D) : Coordinates →L[ℝ] zeroTrace D :=
  backgroundDerivative D (coordinates D p) +
    (ContinuousLinearMap.fst ℝ (zeroTrace D) (Fin 3 → ℝ)).comp (response D s p)

@[simp] theorem totalResponse_apply (D : Domain)
    (s : PDELibNextR45.PhysicalEquation.Parameter D → State D)
    (p : PDELibNextR45.PhysicalEquation.Parameter D) (h : Coordinates) :
    totalResponse D s p h =
      poissonZeroTrace D (fderiv ℝ (densityMap D) (coordinates D p) h) +
        (response D s p h).1 := rfl

theorem selectedTotal_hasFDerivAt (D : Domain) {ρ M K δ₀ : ℝ} (hρ : 0<ρ)
    {s : PDELibNextR45.PhysicalEquation.Parameter D → State D}
    (hf : HasFamily D ρ M K δ₀ s) (hc : ContinuousOn s (AdmissibleSet D ρ M δ₀))
    (p : PDELibNextR45.PhysicalEquation.Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hm : ball p.1.val.val.2 (2*ρ)⊆D.region) :
    HasFDerivAt (selectedTotalCoordinates D s p) (totalResponse D s p) (coordinates D p) := by
  have hs := PDELibNextR49.SameFamilyResponse.selected_hasFDerivAt D hρ hf hc p hp hm
  exact (background_hasFDerivAt D p.1.val.property).add hs.fst

theorem selectedTotal_fderiv (D : Domain) {ρ M K δ₀ : ℝ} (hρ : 0<ρ)
    {s : PDELibNextR45.PhysicalEquation.Parameter D → State D}
    (hf : HasFamily D ρ M K δ₀ s) (hc : ContinuousOn s (AdmissibleSet D ρ M δ₀))
    (p : PDELibNextR45.PhysicalEquation.Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hm : ball p.1.val.val.2 (2*ρ)⊆D.region) :
    fderiv ℝ (selectedTotalCoordinates D s p) (coordinates D p) = totalResponse D s p :=
  (selectedTotal_hasFDerivAt D hρ hf hc p hp hm).fderiv

/-- Explicit chain rule for the actual original coefficient, before selecting a state. -/
def coefficientDerivative (D : Domain) (q : Coordinates) :
    Coordinates →L[ℝ] C(closure D.region,ℝ) :=
  q.2 • ((expMap D (background D q.1) •
    (1 : C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ))).comp
      ((zeroTrace D).subtypeL.comp (backgroundDerivative D q))) +
    (ContinuousLinearMap.snd ℝ (ℝ × ℂ) ℝ).smulRight (expMap D (background D q.1))

theorem coefficient_hasFDerivAt (D : Domain) {q : Coordinates} (hq : 0<q.1.1) :
    HasFDerivAt (coefficientMap D) (coefficientDerivative D q) q := by
  have hb : HasFDerivAt (fun r : Coordinates => background D r.1)
      ((zeroTrace D).subtypeL.comp (backgroundDerivative D q)) q :=
    (zeroTrace D).subtypeL.hasFDerivAt.comp q (background_hasFDerivAt D hq)
  have he := (PDELibNextR39.DetunedSourceCalculus.expMap_hasStrictFDerivAt D
    (background D q.1)).hasFDerivAt.comp q hb
  exact (hasFDerivAt_snd (𝕜:=ℝ) (p:=q)).smul he

theorem coefficient_fderiv_apply (D : Domain) {q : Coordinates} (hq : 0<q.1.1)
    (h : Coordinates) :
    fderiv ℝ (coefficientMap D) q h =
      q.2 • (expMap D (background D q.1) *
        (poissonZeroTrace D (fderiv ℝ (densityMap D) q h):C(closure D.region,ℝ))) +
        h.2 • expMap D (background D q.1) := by
  rw [(coefficient_hasFDerivAt D hq).fderiv]
  rfl

/-- The original projected coefficient times the correction exponential is
exactly the physical coefficient at the total field. -/
theorem coefficient_mul_exp (D : Domain) (q : Coordinates) (u : zeroTrace D) :
    coefficientMap D q * expMap D (u:C(closure D.region,ℝ)) =
      q.2 • expMap D (total D q.1 u:C(closure D.region,ℝ)) := by
  ext x
  change (q.2 * Real.exp (background D q.1 x)) * Real.exp ((u:C(closure D.region,ℝ)) x) =
    q.2 * Real.exp (background D q.1 x + (u:C(closure D.region,ℝ)) x)
  rw [Real.exp_add]
  ring

/-- Differentiating the real physical load and original moving background,
with a fixed correction. -/
theorem coefficient_derivative_mul_exp (D : Domain) {q : Coordinates} (hq : 0<q.1.1)
    (u : zeroTrace D) (h : Coordinates) :
    (fderiv ℝ (coefficientMap D) q h) * expMap D (u:C(closure D.region,ℝ)) =
      h.2 • expMap D (total D q.1 u:C(closure D.region,ℝ)) +
        (q.2 • expMap D (total D q.1 u:C(closure D.region,ℝ))) *
          (poissonZeroTrace D (fderiv ℝ (densityMap D) q h):C(closure D.region,ℝ)) := by
  rw [coefficient_fderiv_apply D hq h]
  ext x
  change (q.2 * (Real.exp (background D q.1 x) * _) + h.2 * Real.exp (background D q.1 x)) *
    Real.exp ((u:C(closure D.region,ℝ)) x) =
    h.2 * Real.exp (background D q.1 x + (u:C(closure D.region,ℝ)) x) +
    (q.2 * Real.exp (background D q.1 x + (u:C(closure D.region,ℝ)) x)) * _
  rw [Real.exp_add]
  ring

/-- Combining the parameter and correction responses gives exactly the
linearized physical exponential source at the total field. -/
theorem total_response_source_identity (D : Domain) {q : Coordinates} (hq : 0<q.1.1)
    (u v : zeroTrace D) (h : Coordinates) :
    (fderiv ℝ (coefficientMap D) q h) * expMap D (u:C(closure D.region,ℝ)) +
      (coefficientMap D q * expMap D (u:C(closure D.region,ℝ))) *
        (v:C(closure D.region,ℝ)) =
      h.2 • expMap D (total D q.1 u:C(closure D.region,ℝ)) +
        (q.2 • expMap D (total D q.1 u:C(closure D.region,ℝ))) *
          (poissonZeroTrace D (fderiv ℝ (densityMap D) q h)+v:C(closure D.region,ℝ)) := by
  rw [coefficient_derivative_mul_exp D hq u h,coefficient_mul_exp D q u]
  rw [mul_add]
  abel

end PDELibNextR50.PhysicalDerivative
