import PDELibNextR46.Bubble.SelectionContinuity
import PDELibNextR46.Bubble.SelectedFamily
import PDELibNextR46.Bubble.PhysicalUniqueness
import PDELibNextR45.Bubble.ContinuousBranch

/-!
# Joint continuity and selection independence of the actual old correction family

Original private PDELib R46 proofs by OpenAI Codex /root. The accepted R41
physical-load families supply actual solutions, quantitative smallness and
actual tangent inverses. A larger geometrically proved nonlinear uniqueness
ball identifies each such selection with a local continuous implicit branch.
Joint continuity is a conclusion, never a hypothesis on the old selection.
The parameter domain is the explicit relative interior load band; no openness
of the matching-load band, original moment C1, reduced zero or unaugmented
concentration branch is asserted. All inherited authors and licenses retained.
Personal research use only; no publication, push or external transmission.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR46.FamilyContinuity
open PDELibNextR7.MovingProjection
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR45.PhysicalEquation (Parameter parameter total)
open PDELibNextR45.PhysicalBranch (IsState isState_iff_map)
open SelectedFamily

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- The original positive scale coordinate is continuous in the fixed parameter space. -/
theorem scale_continuous (D : Domain) :
    Continuous (fun z : Parameter D => z.1.val.val.1) :=
  continuous_fst.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_fst))

/-- Every actual selected state has an actual local branch. The reference
PDE and derivative inverse are inherited from the proved family, not postulated
as extra conclusions of an implicit-function interface. -/
theorem local_branch_of_family (D : Domain) {ρ M K δ₀ : ℝ}
    {s : Parameter D → State D} (h : HasFamily D ρ M K δ₀ s)
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀) :
    ∃ ψ : Parameter D → State D, ψ p=s p ∧ ContinuousAt ψ p ∧
      ∀ᶠ q in 𝓝 p, IsState D q (ψ q) := by
  have H := h p hp
  have hzero := (isState_iff_map D p (s p)).mp H.2.2.1
  obtain ⟨ψ,hsame,hψ,U,hUo,hUp,_hUc,hUs,_hu⟩ :=
    PDELibNextR45.ContinuousBranch.exists_parameterized_branch D (parameter D)
      (PDELibNextR45.PhysicalEquation.parameter_continuous D) p (s p) hzero H.2.2.2
  refine ⟨ψ,hsame,hψ,?_⟩
  have hnear : ∀ᶠ q in 𝓝 p, q∈U := hUo.mem_nhds hUp
  exact hnear.mono (fun q hq =>
    (isState_iff_map D q (ψ q)).mpr (hUs q hq))

/-- Any old physical family satisfying its already proved R41 properties is
jointly continuous after a uniform scale restriction. Any other actual state
in its O(delta) ball agrees with the selected state, including all multipliers. -/
theorem continuousOn_of_hasFamily (D : Domain) {ρ M K δ₀ : ℝ}
    (hρ : 0<ρ) (hM : 0≤M) (hK : 0<K) (hδ₀ : 0<δ₀)
    {s : Parameter D → State D} (h : HasFamily D ρ M K δ₀ s) :
    ∃ δ₁ : ℝ, 0<δ₁ ∧ δ₁≤δ₀ ∧
      ContinuousOn s (AdmissibleSet D ρ M δ₁) ∧
      ∀ z∈AdmissibleSet D ρ M δ₁, ∀ x : State D,
        IsState D z x → ‖x.1‖≤K*z.1.val.val.1 → x=s z := by
  obtain ⟨R,δU,hKR,hδU,Hunique⟩ :=
    PhysicalUniqueness.exists_uniform_state_unique D hρ hM hK
  let δ₁ := min δ₀ δU
  have hδ₁ : 0<δ₁ := lt_min hδ₀ hδU
  have hsmall : δ₁≤δ₀ := min_le_left _ _
  have hs := h.mono D hsmall
  have hsub : AdmissibleSet D ρ M δ₁⊆AdmissibleSet D ρ M δU :=
    AdmissibleSet_mono D ρ M (min_le_right _ _)
  have hbound : ∀ z∈AdmissibleSet D ρ M δ₁,
      ‖(s z).1‖≤K*z.1.val.val.1 := by
    intro z hz
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hs z hz).2.1
  have hu : ∀ z∈AdmissibleSet D ρ M δ₁, ∀ x y : State D,
      IsState D z x → IsState D z y →
      ‖x.1‖≤R*z.1.val.val.1 → ‖y.1‖≤R*z.1.val.val.1 → x=y := by
    intro z hz x y hx hy hxb hyb
    exact Hunique z (hsub hz) x y hxb hyb hx hy
  have hc : ContinuousOn s (AdmissibleSet D ρ M δ₁) := by
    apply SelectionContinuity.continuousOn_of_uniform_bound
      (AdmissibleSet D ρ M δ₁) s (IsState D)
      (fun x : State D => ‖x.1‖) (fun z : Parameter D => z.1.val.val.1)
      continuous_fst.norm (scale_continuous D).continuousOn
      (fun z _ => z.1.val.property) hKR
      (fun z hz => (hs z hz).2.2.1) hbound hu
    intro p hp
    obtain ⟨ψ,hsame,hψ,hrel⟩ := local_branch_of_family D hs p hp
    exact ⟨ψ,hsame,hψ.continuousWithinAt,hrel.filter_mono nhdsWithin_le_nhds⟩
  refine ⟨δ₁,hδ₁,hsmall,hc,?_⟩
  intro z hz x hx hxb
  have hKRδ : K*z.1.val.val.1≤R*z.1.val.val.1 :=
    mul_le_mul_of_nonneg_right hKR.le z.1.val.property.le
  exact hu z hz x (s z) hx (hs z hz).2.2.1 (hxb.trans hKRδ)
    ((hbound z hz).trans hKRδ)

/-- The genuine old physical correction/multiplier selection and its actual
total Dirichlet field are jointly continuous on an explicit admitted domain.
All existence, quantitative bounds and inverse inputs follow from geometry. -/
theorem exists_continuous_family (D : Domain) {ρ M : ℝ}
    (hρ : 0<ρ) (hM : 0<M) :
    ∃ K δ₀ : ℝ, 0<K ∧ 0<δ₀ ∧
      ∃ s : Parameter D → State D,
        HasFamily D ρ M K δ₀ s ∧
        ContinuousOn s (AdmissibleSet D ρ M δ₀) ∧
        ContinuousOn (fun z => total D z.1 (s z).1) (AdmissibleSet D ρ M δ₀) ∧
        ∀ z∈AdmissibleSet D ρ M δ₀, ∀ x : State D,
          IsState D z x → ‖x.1‖≤K*z.1.val.val.1 → x=s z := by
  obtain ⟨K,δF,hK,hδF,s,hs⟩ := exists_family D hρ hM
  obtain ⟨δ₀,hδ₀,hle,hcont,hunique⟩ :=
    continuousOn_of_hasFamily D hρ hM.le hK hδF hs
  exact ⟨K,δ₀,hK,hδ₀,s,hs.mono D hle,hcont,
    PDELibNextR45.PhysicalBranch.total_field_continuousOn D s _ hcont,hunique⟩

end PDELibNextR46.FamilyContinuity
