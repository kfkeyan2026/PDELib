import PDELibNextR49.Bubble.SelectedC1
import PDELibNextR49.Bubble.ResidualDerivative

/-!
# Actual derivatives of the same selected physical family

Original private PDELib R49 proofs by OpenAI Codex /root. These theorems
discharge the differentiable-branch and local-equation inputs of the chain
rule using the proved C¹ regularity and actual PDE of the existing selection.
The final existential theorem assumes only the accepted domain and positive
geometric constants. All three moving moments and all true-source terms are
retained. No multiplier elimination or scale-zero uniform estimate is claimed.
Retain inherited authors, sources and license notices. Personal research only;
no external publication or transmission.
-/
noncomputable section
open Set Metric
open scoped Topology ContDiff
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR49.SameFamilyResponse
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace poissonZeroTrace)
open PDELibNextR45.NonlinearBlock (State ambientDerivative stateField)
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR38.DetunedStability (expMap)
open PDELibNextR46.SelectedFamily
open GeometryChart (Coordinates coordinates)
open SelectedC1 (selectedCoordinates selectedTotalCoordinates)
open ResidualDerivative (parameterDerivative coefficientMap densityMap sectionMap momentMap)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- The actual derivative of the existing selection in Euclidean coordinates. -/
def response (D : Domain) (s : Parameter D → State D) (p : Parameter D) :
    Coordinates →L[ℝ] State D :=
  fderiv ℝ (selectedCoordinates D s p) (coordinates D p)

theorem selected_hasFDerivAt (D : Domain) {ρ M K δ₀ : ℝ} (hρ : 0<ρ)
    {s : Parameter D → State D} (hf : HasFamily D ρ M K δ₀ s)
    (hc : ContinuousOn s (AdmissibleSet D ρ M δ₀))
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hm : ball p.1.val.val.2 (2*ρ)⊆D.region) :
    HasFDerivAt (selectedCoordinates D s p) (response D s p) (coordinates D p) :=
  ((SelectedC1.selectedCoordinates_contDiffAt D hρ hf hc p hp hm).differentiableAt
    (by norm_num)).hasFDerivAt

/-- The original full state tangent applied to the true selected derivative. -/
theorem selected_response_balance (D : Domain) {ρ M K δ₀ : ℝ} (hρ : 0<ρ)
    {s : Parameter D → State D} (hf : HasFamily D ρ M K δ₀ s)
    (hc : ContinuousOn s (AdmissibleSet D ρ M δ₀))
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hm : ball p.1.val.val.2 (2*ρ)⊆D.region) (h : Coordinates) :
    ambientDerivative D (ResidualC1.data D (coordinates D p)) (s p) (response D s p h) =
      -parameterDerivative D (coordinates D p) (s p) h := by
  have he := ResidualDerivative.branch_derivative_balance D p.1.val.property
    (selectedCoordinates D s p) (response D s p)
    (selected_hasFDerivAt D hρ hf hc p hp hm)
    (SelectedC1.selected_residual_eventually_zero D hρ hf p hp hm) h
  simpa only [SelectedC1.selectedCoordinates_coordinates] using he

/-- All actual moving-data terms, without an assumed branch derivative. -/
theorem selected_response_explicit (D : Domain) {ρ M K δ₀ : ℝ} (hρ : 0<ρ)
    {s : Parameter D → State D} (hf : HasFamily D ρ M K δ₀ s)
    (hc : ContinuousOn s (AdmissibleSet D ρ M δ₀))
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hm : ball p.1.val.val.2 (2*ρ)⊆D.region) (h : Coordinates) :
    ambientDerivative D (ResidualC1.data D (coordinates D p)) (s p) (response D s p h) =
      (poissonZeroTrace D
        ((fderiv ℝ (coefficientMap D) (coordinates D p) h)*expMap D (stateField D (s p)) -
          fderiv ℝ (densityMap D) (coordinates D p) h) +
          (fderiv ℝ (sectionMap D) (coordinates D p) h) (s p).2,
        -(fderiv ℝ (momentMap D) (coordinates D p) h) (s p).1) := by
  have he := ResidualDerivative.branch_derivative_balance_explicit D p.1.val.property
    (selectedCoordinates D s p) (response D s p)
    (selected_hasFDerivAt D hρ hf hc p hp hm)
    (SelectedC1.selected_residual_eventually_zero D hρ hf p hp hm) h
  simpa only [SelectedC1.selectedCoordinates_coordinates] using he

/-- The moment of the correction derivative is the actual moving-moment defect. -/
theorem selected_response_moment (D : Domain) {ρ M K δ₀ : ℝ} (hρ : 0<ρ)
    {s : Parameter D → State D} (hf : HasFamily D ρ M K δ₀ s)
    (hc : ContinuousOn s (AdmissibleSet D ρ M δ₀))
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hm : ball p.1.val.val.2 (2*ρ)⊆D.region) (h : Coordinates) :
    momentMap D (coordinates D p) (response D s p h).1 =
      -(fderiv ℝ (momentMap D) (coordinates D p) h) (s p).1 := by
  exact congrArg Prod.snd (selected_response_explicit D hρ hf hc p hp hm h)

/-- A genuine selected physical family with its proved derivative equation.
No solution, inverse, differentiability or residual identity is an input. -/
theorem exists_same_family_response (D : Domain) {ρ M : ℝ} (hρ : 0<ρ) (hM : 0<M) :
    ∃ K δ₀ : ℝ, 0<K ∧ 0<δ₀ ∧ ∃ s : Parameter D → State D,
      HasFamily D ρ M K δ₀ s ∧
      ContinuousOn s (AdmissibleSet D ρ M δ₀) ∧
      (∀ z∈AdmissibleSet D ρ M δ₀, ∀ x : State D,
        PDELibNextR45.PhysicalBranch.IsState D z x → ‖x.1‖≤K*z.1.val.val.1 → x=s z) ∧
      ∀ p∈AdmissibleSet D ρ M δ₀, ball p.1.val.val.2 (2*ρ)⊆D.region →
        ContDiffAt ℝ 1 (selectedCoordinates D s p) (coordinates D p) ∧
        ContDiffAt ℝ 1 (selectedTotalCoordinates D s p) (coordinates D p) ∧
        ∀ h : Coordinates,
          ambientDerivative D (ResidualC1.data D (coordinates D p)) (s p) (response D s p h) =
            -parameterDerivative D (coordinates D p) (s p) h ∧
          momentMap D (coordinates D p) (response D s p h).1 =
            -(fderiv ℝ (momentMap D) (coordinates D p) h) (s p).1 := by
  obtain ⟨K,δ₀,hK,hδ₀,s,hf,hc,_ht,hu,hr⟩ :=
    SelectedC1.exists_same_selected_c1_family D hρ hM
  refine ⟨K,δ₀,hK,hδ₀,s,hf,hc,hu,?_⟩
  intro p hp hm
  refine ⟨(hr p hp hm).1,(hr p hp hm).2,?_⟩
  intro h
  exact ⟨selected_response_balance D hρ hf hc p hp hm h,
    selected_response_moment D hρ hf hc p hp hm h⟩

end PDELibNextR49.SameFamilyResponse
