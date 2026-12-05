import PDELibNextR47.Bubble.ParameterDomain
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Genuine open Euclidean coordinates for the original physical parameters

Original private PDELib R49 proofs by OpenAI Codex (contributor geometry_r49).
A compact support ball contained in the actual open domain has a positive
thickening margin. Continuity of its radius and centre proves openness in the
unconstrained real scale/complex centre coordinates. The old nested admissible
subtype is reconstructed exactly, not given a spurious vector-space instance.
The local ambient map equals that reconstruction on this true open set; its
arbitrary value outside is never used for a physical assertion.
All inherited PDELib and Mathlib authors/notices are retained. Private personal
research only; no external publication, push or transmission.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace PDELibNextR49.GeometryChart
open PDELibNextR7.MovingProjection
open PDELibNextR28.BubbleMomentOperatorParameters (AdmissibleParameter)
open PDELibNextR45.PhysicalEquation (Parameter)

abbrev Coordinates := (ℝ × ℂ) × ℝ

/-- Exactly the old positive-scale and compact support-ball geometry. -/
def geometrySet (D : Domain) : Set (ℝ × ℂ) :=
  {p | 0<p.1 ∧ closedBall p.2 (2*(p.1*Real.exp 1))⊆D.region}

/-- Unlike the nested-subtype formulation, this is openness in all Euclidean
scale and centre coordinates. No smoothness of the boundary is needed. -/
theorem geometrySet_isOpen (D : Domain) : IsOpen (geometrySet D) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨ε,hε,hmargin⟩ := (isCompact_closedBall p.2 (2*(p.1*Real.exp 1))).exists_cthickening_subset_open D.isOpen hp.2
  have hr : 0≤2*(p.1*Real.exp 1) :=
    mul_nonneg (by norm_num) (mul_nonneg hp.1.le (Real.exp_pos _).le)
  rw [cthickening_closedBall hε.le hr] at hmargin
  have hc : Continuous (fun q : ℝ × ℂ => 2*(q.1*Real.exp 1)+dist q.2 p.2) :=
    (continuous_const.mul (continuous_fst.mul continuous_const)).add
      (continuous_snd.dist continuous_const)
  have hb : 2*(p.1*Real.exp 1)+dist p.2 p.2 < ε+2*(p.1*Real.exp 1) := by
    simp only [dist_self,add_zero]
    linarith
  filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hp.1,
    hc.continuousAt.eventually_lt continuousAt_const hb] with q hq hdist
  refine ⟨hq,?_⟩
  intro x hx
  apply hmargin
  simp only [mem_closedBall] at hx ⊢
  have ht := dist_triangle x q.2 p.2
  linarith

/-- The admissible real load/geometry coordinates; load is not restricted here. -/
def parameterSet (D : Domain) : Set Coordinates := {q | q.1∈geometrySet D}

theorem parameterSet_isOpen (D : Domain) : IsOpen (parameterSet D) :=
  (geometrySet_isOpen D).preimage continuous_fst

/-- Flatten only the nested geometric proofs; the actual parameters are unchanged. -/
def coordinates (D : Domain) (z : Parameter D) : Coordinates := (z.1.val.val,z.2)

theorem coordinates_mem (D : Domain) (z : Parameter D) : coordinates D z∈parameterSet D :=
  ⟨z.1.val.property,z.1.property⟩

theorem coordinates_continuous (D : Domain) : Continuous (coordinates D) :=
  ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd

/-- Canonical reconstruction of the original nested physical parameter. -/
def ofCoordinates (D : Domain) (q : Coordinates) (hq : q∈parameterSet D) : Parameter D :=
  (⟨⟨q.1,hq.1⟩,hq.2⟩,q.2)

@[simp] theorem coordinates_ofCoordinates (D : Domain) (q : Coordinates)
    (hq : q∈parameterSet D) : coordinates D (ofCoordinates D q hq)=q := rfl

@[simp] theorem ofCoordinates_coordinates (D : Domain) (z : Parameter D) :
    ofCoordinates D (coordinates D z) (coordinates_mem D z)=z := rfl

/-- Reconstruction is continuous on the actual open coordinate domain. -/
theorem ofCoordinates_continuous (D : Domain) :
    Continuous (fun q : parameterSet D => ofCoordinates D q q.property) := by
  apply Continuous.prodMk _ (continuous_snd.comp continuous_subtype_val)
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact continuous_fst.comp continuous_subtype_val

/-- Exact topological correspondence, with no normed-space structure placed on
an admissibility subtype. Differentiation is done in `Coordinates`. -/
def parameterHomeomorph (D : Domain) : parameterSet D ≃ₜ Parameter D where
  toFun q := ofCoordinates D q q.property
  invFun z := ⟨coordinates D z,coordinates_mem D z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ofCoordinates_continuous D
  continuous_invFun := (coordinates_continuous D).subtype_mk _

/-- Total ambient extension used only locally inside the genuine open domain. -/
def parameterAt (D : Domain) (fallback : Parameter D) (q : Coordinates) : Parameter D := by
  classical
  exact if hq : q∈parameterSet D then ofCoordinates D q hq else fallback

theorem parameterAt_eq (D : Domain) (fallback : Parameter D) {q : Coordinates}
    (hq : q∈parameterSet D) : parameterAt D fallback q=ofCoordinates D q hq := by
  simp only [parameterAt,dite_eq_left hq]

@[simp] theorem parameterAt_coordinates (D : Domain) (fallback z : Parameter D) :
    parameterAt D fallback (coordinates D z)=z := by
  rw [parameterAt_eq D fallback (coordinates_mem D z),ofCoordinates_coordinates]

theorem coordinates_parameterAt (D : Domain) (fallback : Parameter D) {q : Coordinates}
    (hq : q∈parameterSet D) : coordinates D (parameterAt D fallback q)=q := by
  rw [parameterAt_eq D fallback hq,coordinates_ofCoordinates]

/-- Reconstruction remains continuous as an ambient map at every admissible
coordinate; the outside fallback has no effect in its neighbourhood. -/
theorem parameterAt_continuousAt (D : Domain) (fallback : Parameter D)
    {q : Coordinates} (hq : q∈parameterSet D) : ContinuousAt (parameterAt D fallback) q := by
  have hc : ContinuousOn (parameterAt D fallback) (parameterSet D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun q : parameterSet D => parameterAt D fallback q)
    have he : (fun q : parameterSet D => parameterAt D fallback q) =
        (fun q : parameterSet D => ofCoordinates D q q.property) := by
      funext r
      exact parameterAt_eq D fallback r.property
    rw [he]
    exact ofCoordinates_continuous D
  exact hc.continuousAt ((parameterSet_isOpen D).mem_nhds hq)

/-- Every old physical parameter is a genuine interior point in Euclidean
coordinates, including variation of both centre coordinates and of the load. -/
theorem parameterAt_continuousAt_coordinates (D : Domain) (fallback z : Parameter D) :
    ContinuousAt (parameterAt D fallback) (coordinates D z) :=
  parameterAt_continuousAt D fallback (coordinates_mem D z)

end PDELibNextR49.GeometryChart
