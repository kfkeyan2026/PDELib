import PDELibNextR50.Bubble.ResponseUniqueness

/-!
# The same physical family and its uniquely characterized weak derivative

Original private PDELib R50 proofs by OpenAI Codex /root. The final existence
statement starts from the accepted domain and positive geometric constants.
It returns the same nonlinear selected family, its actual total-field and
multiplier derivative, and uniqueness from the genuine weak Jacobi PDE and
moving-moment condition. It assumes neither a solution nor an inverse nor a
derivative PDE. All inherited source, author and license notices are retained.
Personal research only; no publication or external transmission. The family
is still augmented and the claims are local at positive scale.
-/
noncomputable section
open Set Metric
open scoped Topology
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR50.SameFamilyWeakResponse
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace poissonZeroTrace)
open PDELibNextR26.JacobiOperator (IsJacobiSolution)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR46.SelectedFamily (HasFamily AdmissibleSet)
open PDELibNextR49.GeometryChart (Coordinates coordinates)
open PDELibNextR49.ResidualDerivative (densityMap momentMap)
open PDELibNextR49.SameFamilyResponse (response)
open PDELibNextR49.SelectedC1 (selectedCoordinates selectedTotalCoordinates)
open ResponseWeakPDE (physicalPotential totalSource)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- The same total physical field and original three multipliers. -/
def physicalSelection (D : Domain) (s : Parameter D → State D) (p : Parameter D)
    (q : Coordinates) : State D :=
  (selectedTotalCoordinates D s p q,(selectedCoordinates D s p q).2)

/-- The actual derivative of the physical field and multipliers together. -/
def physicalResponse (D : Domain) (s : Parameter D → State D) (p : Parameter D) :
    Coordinates →L[ℝ] State D :=
  (PhysicalDerivative.totalResponse D s p).prod
    ((ContinuousLinearMap.snd ℝ (zeroTrace D) (Fin 3 → ℝ)).comp (response D s p))

@[simp] theorem physicalResponse_apply (D : Domain) (s : Parameter D → State D)
    (p : Parameter D) (h : Coordinates) :
    physicalResponse D s p h =
      (PhysicalDerivative.totalResponse D s p h,(response D s p h).2) := rfl

/-- A physical weak response includes the moving moment of the correction
variation W minus the actual differentiated Poisson background. -/
def IsResponse (D : Domain) (p : Parameter D) (x : State D) (h : Coordinates)
    (y : State D) : Prop :=
  IsJacobiSolution D (physicalPotential D (coordinates D p) x)
    (totalSource D (coordinates D p) x h y.2) (y.1:C(closure D.region,ℝ)) ∧
  momentMap D (coordinates D p)
    (y.1-poissonZeroTrace D (fderiv ℝ (densityMap D) (coordinates D p) h)) =
      -(fderiv ℝ (momentMap D) (coordinates D p) h) x.1

theorem selected_physical_hasFDerivAt (D : Domain) {ρ M K δ₀ : ℝ} (hρ : 0<ρ)
    {s : Parameter D → State D} (hf : HasFamily D ρ M K δ₀ s)
    (hc : ContinuousOn s (AdmissibleSet D ρ M δ₀))
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hm : ball p.1.val.val.2 (2*ρ)⊆D.region) :
    HasFDerivAt (physicalSelection D s p) (physicalResponse D s p) (coordinates D p) :=
  (PhysicalDerivative.selectedTotal_hasFDerivAt D hρ hf hc p hp hm).prodMk
    (PDELibNextR49.SameFamilyResponse.selected_hasFDerivAt D hρ hf hc p hp hm).snd

theorem selected_isResponse (D : Domain) {ρ M K δ₀ : ℝ} (hρ : 0<ρ)
    {s : Parameter D → State D} (hf : HasFamily D ρ M K δ₀ s)
    (hc : ContinuousOn s (AdmissibleSet D ρ M δ₀))
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hm : ball p.1.val.val.2 (2*ρ)⊆D.region) (h : Coordinates) :
    IsResponse D p (s p) h (physicalResponse D s p h) := by
  refine ⟨ResponseWeakPDE.selected_total_jacobi D hρ hf hc p hp hm h,?_⟩
  change momentMap D (coordinates D p)
    (PhysicalDerivative.totalResponse D s p h -
      poissonZeroTrace D (fderiv ℝ (densityMap D) (coordinates D p) h)) = _
  have hv : PhysicalDerivative.totalResponse D s p h -
      poissonZeroTrace D (fderiv ℝ (densityMap D) (coordinates D p) h) =
        (response D s p h).1 := by
    rw [PhysicalDerivative.totalResponse_apply]
    abel
  rw [hv]
  exact PDELibNextR49.SameFamilyResponse.selected_response_moment D hρ hf hc p hp hm h

/-- No representation or tangent equality is imposed on the candidate. -/
theorem selected_response_unique (D : Domain) {ρ M K δ₀ : ℝ} (hρ : 0<ρ)
    {s : Parameter D → State D} (hf : HasFamily D ρ M K δ₀ s)
    (hc : ContinuousOn s (AdmissibleSet D ρ M δ₀))
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hm : ball p.1.val.val.2 (2*ρ)⊆D.region) (h : Coordinates)
    (y : State D) (hy : IsResponse D p (s p) h y) :
    y=physicalResponse D s p h :=
  ResponseUniqueness.selected_total_unique D hρ hf hc p hp hm h y.1 y.2 hy.1 hy.2

/-- A true nonlinear family and its unique physical weak derivative pair,
obtained without an input solution, inverse, differentiability or weak PDE. -/
theorem exists_same_family_weak_response (D : Domain) {ρ M : ℝ} (hρ : 0<ρ) (hM : 0<M) :
    ∃ K δ₀ : ℝ, 0<K ∧ 0<δ₀ ∧ ∃ s : Parameter D → State D,
      HasFamily D ρ M K δ₀ s ∧
      ContinuousOn s (AdmissibleSet D ρ M δ₀) ∧
      (∀ z∈AdmissibleSet D ρ M δ₀, ∀ x : State D,
        PDELibNextR45.PhysicalBranch.IsState D z x → ‖x.1‖≤K*z.1.val.val.1 → x=s z) ∧
      ∀ p∈AdmissibleSet D ρ M δ₀, ball p.1.val.val.2 (2*ρ)⊆D.region →
        HasFDerivAt (physicalSelection D s p) (physicalResponse D s p) (coordinates D p) ∧
        ∀ h : Coordinates,
          IsResponse D p (s p) h (physicalResponse D s p h) ∧
          ∀ y : State D, IsResponse D p (s p) h y → y=physicalResponse D s p h := by
  obtain ⟨K,δ₀,hK,hδ₀,s,hf,hc,_ht,hu,_hr⟩ :=
    PDELibNextR49.SelectedC1.exists_same_selected_c1_family D hρ hM
  refine ⟨K,δ₀,hK,hδ₀,s,hf,hc,hu,?_⟩
  intro p hp hm
  refine ⟨selected_physical_hasFDerivAt D hρ hf hc p hp hm,?_⟩
  intro h
  exact ⟨selected_isResponse D hρ hf hc p hp hm h,
    selected_response_unique D hρ hf hc p hp hm h⟩

end PDELibNextR50.SameFamilyWeakResponse
