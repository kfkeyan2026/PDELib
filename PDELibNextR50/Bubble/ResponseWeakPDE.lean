import PDELibNextR50.Bubble.SourceDerivative
import PDELibNextR50.Bubble.PhysicalDerivative

/-!
# The actual spatial weak equation for moving-parameter responses

Original private PDELib R50 proofs by OpenAI Codex (contributor pde_r50).
The checked same-family Banach derivative balance is converted to the original
weak Dirichlet Jacobi PDE, using the genuine Poisson solver and its proved
weak uniqueness. Both the derivative of each actual source and the derivative
of its multiplier are retained. The background variation is incorporated in
the total physical response, with an exact reversible correction/total bridge.
This is a positive-scale statement for the augmented scalar family, not a
uniform inverse estimate or a vanishing-multiplier concentration theorem.
Retain all inherited author, source and license notices. Personal research
only; no external publication or transmission.
-/
noncomputable section
open Set Metric
open scoped Topology ContDiff
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR50.ResponseWeakPDE
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace poisson poissonZeroTrace)
open PDELibNextR26.JacobiOperator (IsJacobiSolution isJacobiSolution_iff jacobi_apply potential_apply)
open PDELibNextR45.NonlinearBlock (State ambientDerivative stateField)
open PDELibNextR38.DetunedStability (expMap)
open PDELibNextR46.SelectedFamily (HasFamily AdmissibleSet)
open PDELibNextR49.ResidualDerivative (coefficientMap densityMap sectionMap parameterDerivative)
open PDELibNextR49.GeometryChart (Coordinates coordinates)
open PDELibNextR49.SameFamilyResponse (response)
open SourceDerivative (sourceOperator)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- The actual physical Jacobi potential at the reconstructed total field. -/
def physicalPotential (D : Domain) (q : Coordinates) (x : State D) :
    C(closure D.region,ℝ) :=
  q.2 • expMap D (PDELibNextR49.CoefficientsC1.total D q.1 x.1 : C(closure D.region,ℝ))

/-- Actual source of the correction derivative, including the moving modes. -/
def correctionSource (D : Domain) (q : Coordinates) (x : State D)
    (h : Coordinates) (b : Fin 3 → ℝ) : C(closure D.region,ℝ) :=
  (fderiv ℝ (coefficientMap D) q h)*expMap D (stateField D x) -
    fderiv ℝ (densityMap D) q h +
    (fderiv ℝ (sourceOperator D) q h) x.2 + sourceOperator D q b

/-- Genuine total-field source: load derivative, moving modes, and multiplier derivative. -/
def totalSource (D : Domain) (q : Coordinates) (x : State D)
    (h : Coordinates) (b : Fin 3 → ℝ) : C(closure D.region,ℝ) :=
  h.2 • expMap D (PDELibNextR49.CoefficientsC1.total D q.1 x.1 : C(closure D.region,ℝ)) +
    (fderiv ℝ (sourceOperator D) q h) x.2 + sourceOperator D q b

/-- Full physical variation, rather than the correction variation alone. -/
def totalIncrement (D : Domain) (q h : Coordinates) (v : zeroTrace D) : zeroTrace D :=
  poissonZeroTrace D (fderiv ℝ (densityMap D) q h) + v

/-- The actual state-tangent identity implies a genuine Poisson equation. -/
theorem correction_poisson_of_balance (D : Domain) {q : Coordinates} (hq : 0<q.1.1)
    (x y : State D) (h : Coordinates)
    (hb : ambientDerivative D (PDELibNextR49.ResidualC1.data D q) x y =
      -parameterDerivative D q x h) :
    y.1 = poissonZeroTrace D (correctionSource D q x h y.2 +
      (coefficientMap D q*expMap D (stateField D x))*(y.1:C(closure D.region,ℝ))) := by
  rw [PDELibNextR45.NonlinearBlock.ambientDerivative_eq_block,
    PDELibNextR45.NonlinearBlock.ambientBlock_apply,
    PDELibNextR49.ResidualDerivative.parameterDerivative_apply] at hb
  have he := congrArg Prod.fst hb
  change y.1 - poissonZeroTrace D
      ((coefficientMap D q*expMap D (stateField D x))*(y.1:C(closure D.region,ℝ))) -
      sectionMap D q y.2 =
    -(-poissonZeroTrace D ((fderiv ℝ (coefficientMap D) q h)*expMap D (stateField D x) -
      fderiv ℝ (densityMap D) q h) - (fderiv ℝ (sectionMap D) q h) x.2) at he
  rw [SourceDerivative.section_apply,SourceDerivative.section_fderiv_apply D hq] at he
  have he' := sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp he)
  calc
    y.1 = _ := he'
    _ = _ := by simp only [correctionSource,map_add,map_sub]; abel

/-- The correction response satisfies the original spatial weak Dirichlet PDE. -/
theorem correction_jacobi_of_balance (D : Domain) {q : Coordinates} (hq : 0<q.1.1)
    (x y : State D) (h : Coordinates)
    (hb : ambientDerivative D (PDELibNextR49.ResidualC1.data D q) x y =
      -parameterDerivative D q x h) :
    IsJacobiSolution D (coefficientMap D q*expMap D (stateField D x))
      (correctionSource D q x h y.2) (y.1:C(closure D.region,ℝ)) := by
  rw [isJacobiSolution_iff,jacobi_apply,potential_apply]
  have he := congrArg (fun w : zeroTrace D => (w:C(closure D.region,ℝ)))
    (correction_poisson_of_balance D hq x y h hb)
  change (y.1:C(closure D.region,ℝ)) = poisson D
    (correctionSource D q x h y.2 +
      (coefficientMap D q*expMap D (stateField D x))*(y.1:C(closure D.region,ℝ))) at he
  rw [map_add] at he
  exact sub_eq_iff_eq_add.mpr he

/-- Exact chain rule cancellation for the physical source. -/
theorem correctionSource_eq_totalSource (D : Domain) {q : Coordinates} (hq : 0<q.1.1)
    (x : State D) (h : Coordinates) (b : Fin 3 → ℝ) :
    correctionSource D q x h b = totalSource D q x h b +
      physicalPotential D q x *
        (poissonZeroTrace D (fderiv ℝ (densityMap D) q h):C(closure D.region,ℝ)) -
      fderiv ℝ (densityMap D) q h := by
  unfold correctionSource totalSource physicalPotential
  change (fderiv ℝ (coefficientMap D) q h)*expMap D (x.1:C(closure D.region,ℝ)) - _ + _ + _ = _
  rw [PhysicalDerivative.coefficient_derivative_mul_exp D hq x.1 h]
  abel

/-- Reversible spatial weak-PDE passage from correction to total response. -/
theorem total_jacobi_iff_correction (D : Domain) {q : Coordinates} (hq : 0<q.1.1)
    (x : State D) (h : Coordinates) (v : zeroTrace D) (b : Fin 3 → ℝ) :
    IsJacobiSolution D (physicalPotential D q x) (totalSource D q x h b)
      (totalIncrement D q h v:C(closure D.region,ℝ)) ↔
    IsJacobiSolution D (coefficientMap D q*expMap D (stateField D x))
      (correctionSource D q x h b) (v:C(closure D.region,ℝ)) := by
  rw [isJacobiSolution_iff,isJacobiSolution_iff,jacobi_apply,jacobi_apply,
    potential_apply,potential_apply]
  have hV : coefficientMap D q*expMap D (stateField D x) = physicalPotential D q x :=
    PhysicalDerivative.coefficient_mul_exp D q x.1
  rw [hV,correctionSource_eq_totalSource D hq]
  change (poisson D (fderiv ℝ (densityMap D) q h)+(v:C(closure D.region,ℝ)) -
      poisson D (physicalPotential D q x *
        (poisson D (fderiv ℝ (densityMap D) q h)+(v:C(closure D.region,ℝ)))) =
      poisson D (totalSource D q x h b)) ↔ _
  rw [mul_add,map_add,map_sub,map_add]
  simp only [PDELibNextR25.DomainPoissonOperator.poissonZeroTrace_coe]
  constructor
  · intro he
    calc
      (v:C(closure D.region,ℝ)) - poisson D (physicalPotential D q x*(v:C(closure D.region,ℝ))) =
          (poisson D (fderiv ℝ (densityMap D) q h)+(v:C(closure D.region,ℝ)) -
            (poisson D (physicalPotential D q x*poisson D (fderiv ℝ (densityMap D) q h))+
              poisson D (physicalPotential D q x*(v:C(closure D.region,ℝ))))) +
          poisson D (physicalPotential D q x*poisson D (fderiv ℝ (densityMap D) q h)) -
          poisson D (fderiv ℝ (densityMap D) q h) := by abel
      _ = _ := by rw [he]
  · intro he
    calc
      _ = ((v:C(closure D.region,ℝ)) -
          poisson D (physicalPotential D q x*(v:C(closure D.region,ℝ)))) -
          poisson D (physicalPotential D q x*poisson D (fderiv ℝ (densityMap D) q h)) +
          poisson D (fderiv ℝ (densityMap D) q h) := by abel
      _ = _ := by rw [he]; abel

/-- The genuine weak equation for the full physical parameter response. -/
theorem total_jacobi_of_balance (D : Domain) {q : Coordinates} (hq : 0<q.1.1)
    (x y : State D) (h : Coordinates)
    (hb : ambientDerivative D (PDELibNextR49.ResidualC1.data D q) x y =
      -parameterDerivative D q x h) :
    IsJacobiSolution D (physicalPotential D q x) (totalSource D q x h y.2)
      (totalIncrement D q h y.1:C(closure D.region,ℝ)) :=
  (total_jacobi_iff_correction D hq x h y.1 y.2).mpr
    (correction_jacobi_of_balance D hq x y h hb)

/-- All prerequisites come from the same existing selected physical family. -/
theorem selected_total_jacobi (D : Domain) {ρ M K δ₀ : ℝ} (hρ : 0<ρ)
    {s : PDELibNextR45.PhysicalEquation.Parameter D → State D}
    (hf : HasFamily D ρ M K δ₀ s) (hc : ContinuousOn s (AdmissibleSet D ρ M δ₀))
    (p : PDELibNextR45.PhysicalEquation.Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hm : ball p.1.val.val.2 (2*ρ)⊆D.region) (h : Coordinates) :
    IsJacobiSolution D (physicalPotential D (coordinates D p) (s p))
      (totalSource D (coordinates D p) (s p) h (response D s p h).2)
      (PhysicalDerivative.totalResponse D s p h:C(closure D.region,ℝ)) := by
  rw [PhysicalDerivative.totalResponse_apply]
  exact total_jacobi_of_balance D p.1.val.property (s p) (response D s p h) h
    (PDELibNextR49.SameFamilyResponse.selected_response_balance D hρ hf hc p hp hm h)

end PDELibNextR50.ResponseWeakPDE
