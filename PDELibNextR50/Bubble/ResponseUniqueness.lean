import PDELibNextR50.Bubble.ResponseWeakPDE

/-!
# Uniqueness of the actual weak derivative and multiplier pair

Original private PDELib R50 proofs by OpenAI Codex /root. The original weak
PDE and the moving-moment condition are equivalent to the full state tangent
equation. The proved inverse of the actual selected state then determines both
the field derivative and all multiplier derivatives uniquely. The total-field
form includes the differentiated Poisson background. No candidate inverse or
derivative PDE is assumed in the final selected-family construction.
Retain all inherited authors, sources and licenses. Personal research only;
no publication or external transmission. No scale-zero uniform bound claimed.
-/
noncomputable section
open Set Metric
open scoped Topology
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR50.ResponseUniqueness
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace poissonZeroTrace)
open PDELibNextR26.JacobiOperator (IsJacobiSolution)
open PDELibNextR45.NonlinearBlock (State ambientDerivative stateField)
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR38.DetunedStability (expMap)
open PDELibNextR46.SelectedFamily (HasFamily AdmissibleSet)
open PDELibNextR49.GeometryChart (Coordinates coordinates)
open PDELibNextR49.ResidualC1 (data)
open PDELibNextR49.ResidualDerivative (coefficientMap densityMap momentMap sectionMap parameterDerivative)
open PDELibNextR49.SameFamilyResponse (response)
open SourceDerivative (sourceOperator)
open ResponseWeakPDE

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- Exact equivalence with the true weak equation, including its prescribed
moving-moment right side. -/
theorem weak_balance_iff (D : Domain) (p : Parameter D) (x y : State D) (h : Coordinates) :
    ambientDerivative D (data D (coordinates D p)) x y =
        -parameterDerivative D (coordinates D p) x h ↔
      IsJacobiSolution D (coefficientMap D (coordinates D p)*expMap D (stateField D x))
        (correctionSource D (coordinates D p) x h y.2) (y.1:C(closure D.region,ℝ)) ∧
      momentMap D (coordinates D p) y.1 =
        -(fderiv ℝ (momentMap D) (coordinates D p) h) x.1 := by
  let q := coordinates D p
  let F := (fderiv ℝ (coefficientMap D) q h)*expMap D (stateField D x) -
    fderiv ℝ (densityMap D) q h + (fderiv ℝ (sourceOperator D) q h) x.2
  have hr : -parameterDerivative D q x h =
      (poissonZeroTrace D F,-(fderiv ℝ (momentMap D) q h) x.1) := by
    rw [PDELibNextR49.ResidualDerivative.parameterDerivative_apply]
    apply Prod.ext
    · change -(-poissonZeroTrace D _ - (fderiv ℝ (sectionMap D) q h) x.2) = _
      rw [SourceDerivative.section_fderiv_apply D p.1.val.property]
      dsimp [F]
      rw [map_add]
      abel
    · rfl
  change (ambientDerivative D (data D q) x y = -parameterDerivative D q x h) ↔ _
  have hb : ambientDerivative D (data D q) x =
      PDELibNextR44.AmbientBlock.block D p.1.val.property p.1.val.val.2 p.1.property
        ((PDELibNextR45.PhysicalEquation.parameter D p).2.1*expMap D (stateField D x)) :=
    PDELibNextR49.ResidualC1.derivative_eq_original_block D p x
  rw [hr,hb]
  have he := PDELibNextR44.AmbientBlock.block_eq_iff D p.1.val.property
    p.1.val.val.2 p.1.property
    ((PDELibNextR45.PhysicalEquation.parameter D p).2.1*expMap D (stateField D x))
    F (-(fderiv ℝ (momentMap D) q h) x.1) y.1 y.2
  have hm : momentMap D q =
      PDELibNextR28.BubbleMomentDomain.momentsZeroTrace D p.1.val.property
        p.1.val.val.2 p.1.property :=
    PDELibNextR48.MomentC1.momentsZeroTrace_eq_original D p.1.val.property p.1.property
  have hQ := SourceDerivative.sourceOperator_eq_original D (q:=q) p.1.val.property
  change _ ↔ IsJacobiSolution D _ (F+sourceOperator D q y.2) _ ∧ momentMap D q y.1 = _
  rw [hm,hQ]
  exact he

theorem selected_state_injective (D : Domain) {ρ M K δ₀ : ℝ}
    {s : Parameter D → State D} (hf : HasFamily D ρ M K δ₀ s)
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀) :
    Function.Injective (ambientDerivative D (data D (coordinates D p)) (s p)) := by
  change Function.Injective (ambientDerivative D (data D (p.1.val.val,p.2)) (s p))
  rw [PDELibNextR49.ResidualC1.derivative_eq_original_block D p]
  obtain ⟨E,hE⟩ := (hf p hp).2.2.2
  rw [← hE]
  exact E.injective

/-- An arbitrary weak correction candidate with the actual moment defect is
the derivative of the same selected correction, including its multipliers. -/
theorem selected_correction_unique (D : Domain) {ρ M K δ₀ : ℝ} (hρ : 0<ρ)
    {s : Parameter D → State D} (hf : HasFamily D ρ M K δ₀ s)
    (hc : ContinuousOn s (AdmissibleSet D ρ M δ₀))
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hm : ball p.1.val.val.2 (2*ρ)⊆D.region) (h : Coordinates) (v : zeroTrace D)
    (b : Fin 3 → ℝ)
    (hJ : IsJacobiSolution D
      (coefficientMap D (coordinates D p)*expMap D (stateField D (s p)))
      (correctionSource D (coordinates D p) (s p) h b) (v:C(closure D.region,ℝ)))
    (hM : momentMap D (coordinates D p) v =
      -(fderiv ℝ (momentMap D) (coordinates D p) h) (s p).1) :
    (v,b)=response D s p h := by
  apply selected_state_injective D hf p hp
  exact ((weak_balance_iff D p (s p) (v,b) h).mpr ⟨hJ,hM⟩).trans
    (PDELibNextR49.SameFamilyResponse.selected_response_balance D hρ hf hc p hp hm h).symm

/-- Uniqueness is stated directly for arbitrary total-field weak candidates.
Their moment condition is imposed on W minus the true background derivative. -/
theorem selected_total_unique (D : Domain) {ρ M K δ₀ : ℝ} (hρ : 0<ρ)
    {s : Parameter D → State D} (hf : HasFamily D ρ M K δ₀ s)
    (hc : ContinuousOn s (AdmissibleSet D ρ M δ₀))
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hm : ball p.1.val.val.2 (2*ρ)⊆D.region) (h : Coordinates)
    (W : zeroTrace D) (b : Fin 3 → ℝ)
    (hJ : IsJacobiSolution D (physicalPotential D (coordinates D p) (s p))
      (totalSource D (coordinates D p) (s p) h b) (W:C(closure D.region,ℝ)))
    (hM : momentMap D (coordinates D p)
      (W-poissonZeroTrace D (fderiv ℝ (densityMap D) (coordinates D p) h)) =
        -(fderiv ℝ (momentMap D) (coordinates D p) h) (s p).1) :
    (W,b)=(PhysicalDerivative.totalResponse D s p h,(response D s p h).2) := by
  let v := W-poissonZeroTrace D (fderiv ℝ (densityMap D) (coordinates D p) h)
  have hv : totalIncrement D (coordinates D p) h v=W := by
    dsimp [totalIncrement,v]
    abel
  have hj := (total_jacobi_iff_correction D p.1.val.property (s p) h v b).mp
    (by rw [hv]; exact hJ)
  have he := selected_correction_unique D hρ hf hc p hp hm h v b hj hM
  apply Prod.ext
  · have hfirst := congrArg Prod.fst he
    change W-poissonZeroTrace D (fderiv ℝ (densityMap D) (coordinates D p) h) =
      (response D s p h).1 at hfirst
    rw [PhysicalDerivative.totalResponse_apply]
    have H := sub_eq_iff_eq_add.mp hfirst
    exact H.trans (add_comm _ _)
  · have hsecond := congrArg (fun z : State D => z.2) he
    exact hsecond

end PDELibNextR50.ResponseUniqueness
