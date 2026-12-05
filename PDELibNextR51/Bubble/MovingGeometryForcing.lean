import PDELibNextR51.Bubble.WeightedSourceDerivative
import PDELibNextR51.Bubble.WeightedMomentDerivative
import PDELibNextR50.Bubble.SameFamilyWeakResponse

/-!
# Quantitative geometric forcing on the same actual nonlinear family

Original private PDELib R51 proofs by OpenAI Codex /root. The actual source
and original moment derivatives are estimated before using the already proved
O(delta) correction/multiplier bound. No estimate of a full response, reduced
zero, or concentration is asserted. The final existence statement retains
the genuine nonlinear family and its weak derivative specification.
Preserve inherited authors, sources, and licenses. Personal research only;
no publication or external transmission.
-/
noncomputable section
open Set Metric
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR51.MovingGeometryForcing
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR36.SourceNorm (sourceNorm)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR46.SelectedFamily (HasFamily AdmissibleSet)
open PDELibNextR49.GeometryChart (Coordinates coordinates)
open PDELibNextR49.ResidualDerivative (momentMap)
open PDELibNextR50.SourceDerivative (sourceOperator)
open PDELibNextR50.SameFamilyWeakResponse (physicalSelection physicalResponse IsResponse)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- The actual moving-source term of the differentiated physical PDE. -/
def sourceTerm (D : Domain) (q : Coordinates) (x : State D) (h : Coordinates) :
    C(closure D.region,ℝ) := (fderiv ℝ (sourceOperator D) q h) x.2

/-- The actual nonzero prescribed-moment right side. -/
def momentTerm (D : Domain) (q : Coordinates) (x : State D) (h : Coordinates) :
    Fin 3 → ℝ := -(fderiv ℝ (momentMap D) q h) x.1

/-- Only these two actual geometric forcing terms are counted here. -/
def forcingSize (D : Domain) (q : Coordinates) (hq : 0<q.1.1)
    (x : State D) (h : Coordinates) : ℝ :=
  sourceNorm D hq q.1.2 (sourceTerm D q x h)+‖momentTerm D q x h‖

/-- A uniform constant applies to every domain and every positive scale.
The small state bound cancels the true inverse-scale derivative factors. -/
theorem exists_uniform_geometric_forcing_bound :
    ∃ C : ℝ, 0<C ∧ ∀ (D : Domain) (q : Coordinates) (hq : 0<q.1.1)
      (x : State D) (K : ℝ), ‖x.1‖+‖x.2‖≤K*q.1.1 →
      ∀ h : Coordinates, forcingSize D q hq x h≤C*K*‖h.1‖ := by
  obtain ⟨CS,hCS,hS⟩ := WeightedSourceDerivative.exists_sourceOperator_fderiv_weighted_bound
  obtain ⟨CM,hCM,hM⟩ := WeightedMomentDerivative.exists_moment_fderiv_bound
  let C := max CS CM+1
  have hC : 0<C := by dsimp [C]; have := le_max_left CS CM; linarith
  have hSC : CS≤C := by dsimp [C]; have := le_max_left CS CM; linarith
  have hMC : CM≤C := by dsimp [C]; have := le_max_right CS CM; linarith
  refine ⟨C,hC,?_⟩
  intro D q hq x K hx h
  have hs := hS D q.1.1 hq q.1.2 q.2 h x.2
  have hm := hM D q hq h x.1
  have hs' : sourceNorm D hq q.1.2 (sourceTerm D q x h)≤
      (C/q.1.1)*‖h.1‖*‖x.2‖ := by
    apply hs.trans
    gcongr
  have hm' : ‖momentTerm D q x h‖≤(C/q.1.1)*‖h.1‖*‖x.1‖ := by
    rw [momentTerm,norm_neg]
    apply hm.trans
    gcongr
  calc
    forcingSize D q hq x h≤(C/q.1.1)*‖h.1‖*‖x.2‖+
        (C/q.1.1)*‖h.1‖*‖x.1‖ := add_le_add hs' hm'
    _=(C/q.1.1)*‖h.1‖*(‖x.1‖+‖x.2‖) := by ring
    _≤(C/q.1.1)*‖h.1‖*(K*q.1.1) :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg (div_nonneg hC.le hq.le) (norm_nonneg _))
    _=C*K*‖h.1‖ := by field_simp [hq.ne']

/-- The same actual nonlinear family has uniformly controlled moving source
and moment forcing. Its true weak response and uniqueness are retained; no
input family, inverse, derivative estimate or solution is required. -/
theorem exists_same_family_bounded_geometric_forcing (D : Domain) {ρ M : ℝ}
    (hρ : 0<ρ) (hM : 0<M) :
    ∃ C K δ₀ : ℝ, 0<C ∧ 0<K ∧ 0<δ₀ ∧ ∃ s : Parameter D → State D,
      HasFamily D ρ M K δ₀ s ∧
      ContinuousOn s (AdmissibleSet D ρ M δ₀) ∧
      (∀ z∈AdmissibleSet D ρ M δ₀, ∀ x : State D,
        PDELibNextR45.PhysicalBranch.IsState D z x → ‖x.1‖≤K*z.1.val.val.1 → x=s z) ∧
      (∀ p∈AdmissibleSet D ρ M δ₀, ∀ h : Coordinates,
        forcingSize D (coordinates D p) p.1.val.property (s p) h≤C*K*‖h.1‖) ∧
      ∀ p∈AdmissibleSet D ρ M δ₀, ball p.1.val.val.2 (2*ρ)⊆D.region →
        HasFDerivAt (physicalSelection D s p) (physicalResponse D s p) (coordinates D p) ∧
        ∀ h : Coordinates,
          IsResponse D p (s p) h (physicalResponse D s p h) ∧
          ∀ y : State D, IsResponse D p (s p) h y → y=physicalResponse D s p h := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_geometric_forcing_bound
  obtain ⟨K,δ₀,hK,hδ₀,s,hf,hc,hu,hr⟩ :=
    PDELibNextR50.SameFamilyWeakResponse.exists_same_family_weak_response D hρ hM
  refine ⟨C,K,δ₀,hC,hK,hδ₀,s,hf,hc,hu,?_,hr⟩
  intro p hp h
  exact hbound D (coordinates D p) p.1.val.property (s p) K (hf p hp).2.1 h

end PDELibNextR51.MovingGeometryForcing
