import PDELibNextR49.Bubble.ImplicitSelectionC1
import PDELibNextR49.Bubble.GeometryChart
import PDELibNextR49.Bubble.ResidualC1
import PDELibNextR47.Bubble.OpenFamily

/-!
# Joint C¹ of the same selected actual nonlinear family

Original private PDELib R49 proofs by OpenAI Codex (contributor selection_r49).
The accepted R46 family is viewed in actual scale-centre-load coordinates.
Continuity, the genuine residual, and its proved full state inverse identify
this same selection with the local C¹ implicit function. The physical field
is reconstructed using the original Poisson background. The existential
result assumes neither a solution nor an inverse nor branch differentiability.
The PDE remains the original augmented PDE with its three multipliers; these
local positive-scale results assert no scale-zero uniformity or elimination.
Retain all inherited PDELib, Mathlib and upstream author/source notices.
Personal research only; no external publication or transmission.
-/
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR49.SelectedC1
open PDELibNextR7.MovingProjection (Domain)
open PDELibNextR25.DomainPoissonOperator (zeroTrace)
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR45.PhysicalEquation (Parameter)
open PDELibNextR45.PhysicalBranch (IsState)
open PDELibNextR46.SelectedFamily
open GeometryChart (Coordinates coordinates parameterAt)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedAddCommGroup (zeroTrace D) := inferInstance
local instance (D : Domain) : NormedSpace ℝ (zeroTrace D) := inferInstance

/-- Exactly the old selection on the genuine open geometric coordinate set. -/
def selectedCoordinates (D : Domain) (s : Parameter D → State D)
    (fallback : Parameter D) (q : Coordinates) : State D :=
  s (parameterAt D fallback q)

@[simp] theorem selectedCoordinates_coordinates (D : Domain)
    (s : Parameter D → State D) (fallback p : Parameter D) :
    selectedCoordinates D s fallback (coordinates D p)=s p := by
  simp only [selectedCoordinates,GeometryChart.parameterAt_coordinates]

/-- The old actual PDE holds throughout a coordinate neighborhood, for the
same selected correction and multipliers. -/
theorem selected_residual_eventually_zero (D : Domain) {ρ M K δ₀ : ℝ} (hρ : 0<ρ)
    {s : Parameter D → State D} (hf : HasFamily D ρ M K δ₀ s)
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hmargin : ball p.1.val.val.2 (2*ρ)⊆D.region) :
    ∀ᶠ q in 𝓝 (coordinates D p),
      ResidualC1.residual D q (selectedCoordinates D s p q)=0 := by
  obtain ⟨U,hUo,hUp,hUs⟩ :=
    PDELibNextR47.ParameterDomain.exists_open_subset_admissible D hρ hp hmargin
  have hparam := GeometryChart.parameterAt_continuousAt_coordinates D p p
  have hnear : ∀ᶠ q in 𝓝 (coordinates D p), parameterAt D p q∈U := by
    apply hparam.eventually
    simpa only [GeometryChart.parameterAt_coordinates] using
      (show ∀ᶠ y in 𝓝 p, y∈U from hUo.mem_nhds hUp)
  have hvalid : ∀ᶠ q in 𝓝 (coordinates D p), q∈GeometryChart.parameterSet D :=
    (GeometryChart.parameterSet_isOpen D).mem_nhds (GeometryChart.coordinates_mem D p)
  filter_upwards [hnear,hvalid] with q hq hv
  have hstate := (hf (parameterAt D p q) (hUs hq)).2.2.1
  have hz := (ResidualC1.residual_zero_iff D (parameterAt D p q)
    (s (parameterAt D p q))).mpr hstate
  change ResidualC1.residual D (coordinates D (parameterAt D p q))
    (selectedCoordinates D s p q)=0 at hz
  rwa [GeometryChart.coordinates_parameterAt D p hv] at hz

/-- C¹ in actual Euclidean scale, centre and load coordinates of the same
selected family. Its state inverse comes from HasFamily's proved PDE bound. -/
theorem selectedCoordinates_contDiffAt (D : Domain) {ρ M K δ₀ : ℝ} (hρ : 0<ρ)
    {s : Parameter D → State D} (hf : HasFamily D ρ M K δ₀ s)
    (hc : ContinuousOn s (AdmissibleSet D ρ M δ₀))
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hmargin : ball p.1.val.val.2 (2*ρ)⊆D.region) :
    ContDiffAt ℝ 1 (selectedCoordinates D s p) (coordinates D p) := by
  have hsc : ContinuousAt (selectedCoordinates D s p) (coordinates D p) := by
    have hc' : ContinuousAt s (parameterAt D p (coordinates D p)) := by
      simpa only [GeometryChart.parameterAt_coordinates] using
        PDELibNextR47.OpenFamily.continuousAt_of_margin D hρ hc p hp hmargin
    exact hc'.comp (GeometryChart.parameterAt_continuousAt_coordinates D p p)
  have hzero : ResidualC1.residual D (coordinates D p)
      (selectedCoordinates D s p (coordinates D p))=0 := by
    rw [selectedCoordinates_coordinates]
    exact (ResidualC1.residual_zero_iff D p (s p)).mpr ((hf p hp).2.2.1)
  have hI : ((fderiv ℝ (fun z : Coordinates × State D =>
      ResidualC1.residual D z.1 z.2)
      (coordinates D p,selectedCoordinates D s p (coordinates D p))).comp
      (ContinuousLinearMap.inr ℝ Coordinates (State D))).IsInvertible := by
    rw [ResidualC1.residual_partial_fderiv D p.1.val.property]
    change (PDELibNextR45.NonlinearBlock.ambientDerivative D
      (ResidualC1.data D (p.1.val.val,p.2))
      (selectedCoordinates D s p (coordinates D p))).IsInvertible
    rw [ResidualC1.derivative_eq_original_block D p,selectedCoordinates_coordinates]
    exact (hf p hp).2.2.2
  apply ImplicitSelectionC1.contDiffAt_of_continuous_selection
    (fun z : Coordinates × State D => ResidualC1.residual D z.1 z.2)
    (selectedCoordinates D s p) (coordinates D p)
    (ResidualC1.residual_contDiffAt D p.1.val.property _) hI hsc
  filter_upwards [selected_residual_eventually_zero D hρ hf p hp hmargin] with q hq
  exact hq.trans hzero.symm

/-- Original projected-bubble field plus the same selected correction. -/
def selectedTotalCoordinates (D : Domain) (s : Parameter D → State D)
    (fallback : Parameter D) (q : Coordinates) : zeroTrace D :=
  CoefficientsC1.total D q.1 (selectedCoordinates D s fallback q).1

@[simp] theorem selectedTotalCoordinates_coordinates (D : Domain)
    (s : Parameter D → State D) (fallback p : Parameter D) :
    selectedTotalCoordinates D s fallback (coordinates D p)=
      PDELibNextR45.PhysicalEquation.total D p.1 (s p).1 := by
  simp only [selectedTotalCoordinates,selectedCoordinates_coordinates]
  exact CoefficientsC1.total_eq_original D p.1 (s p).1

theorem selectedTotalCoordinates_contDiffAt (D : Domain) {ρ M K δ₀ : ℝ} (hρ : 0<ρ)
    {s : Parameter D → State D} (hf : HasFamily D ρ M K δ₀ s)
    (hc : ContinuousOn s (AdmissibleSet D ρ M δ₀))
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hmargin : ball p.1.val.val.2 (2*ρ)⊆D.region) :
    ContDiffAt ℝ 1 (selectedTotalCoordinates D s p) (coordinates D p) := by
  have hs := selectedCoordinates_contDiffAt D hρ hf hc p hp hmargin
  let f : Coordinates → CoefficientsC1.Geometry × zeroTrace D :=
    fun q => (q.1,(selectedCoordinates D s p q).1)
  have hf' : ContDiffAt ℝ 1 f (coordinates D p) := contDiffAt_fst.prodMk hs.fst
  exact (CoefficientsC1.total_contDiffAt D 1 p.1.val.property).comp
    (f := f) (coordinates D p) hf' 

/-- A family obtained from the original geometric existence construction is
jointly C¹ at every interior-margin positive-scale parameter. The same family
retains its actual PDE, norm bound, continuity and quantitative uniqueness. -/
theorem exists_same_selected_c1_family (D : Domain) {ρ M : ℝ} (hρ : 0<ρ) (hM : 0<M) :
    ∃ K δ₀ : ℝ, 0<K ∧ 0<δ₀ ∧ ∃ s : Parameter D → State D,
      HasFamily D ρ M K δ₀ s ∧
      ContinuousOn s (AdmissibleSet D ρ M δ₀) ∧
      ContinuousOn (fun z => PDELibNextR45.PhysicalEquation.total D z.1 (s z).1)
        (AdmissibleSet D ρ M δ₀) ∧
      (∀ z∈AdmissibleSet D ρ M δ₀, ∀ x : State D,
        IsState D z x → ‖x.1‖≤K*z.1.val.val.1 → x=s z) ∧
      ∀ p∈AdmissibleSet D ρ M δ₀, ball p.1.val.val.2 (2*ρ)⊆D.region →
        ContDiffAt ℝ 1 (selectedCoordinates D s p) (coordinates D p) ∧
        ContDiffAt ℝ 1 (selectedTotalCoordinates D s p) (coordinates D p) := by
  obtain ⟨K,δ₀,hK,hδ₀,s,hs,hc,ht,hu⟩ :=
    PDELibNextR46.FamilyContinuity.exists_continuous_family D hρ hM
  refine ⟨K,δ₀,hK,hδ₀,s,hs,hc,ht,hu,?_⟩
  intro p hp hm
  exact ⟨selectedCoordinates_contDiffAt D hρ hs hc p hp hm,
    selectedTotalCoordinates_contDiffAt D hρ hs hc p hp hm⟩

end PDELibNextR49.SelectedC1
