module

public import PDELib.FunctionSpaces.Sobolev.Complete
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.L2Pullback
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.H1
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Transport of actual domain L² classes to OpenAI's global coordinate spaces.

The scalar map first extends by zero and then changes from Euclidean coordinates
to the finite Pi type by the volume-preserving `WithLp.toLp` equivalence. The
gradient map assembles the scalar weak partials as an actual vector-valued L² class.
No representative is identified pointwise: all evaluation formulas are a.e.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PDELib.FunctionSpaces.Sobolev.OpenAIBridge
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (m + 1))
local notation "C" => CellCoordinates m

/-- The coordinate change has the same numerical coordinates and preserves volume. -/
def coordinates : C ≃L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).symm

theorem coordinates_measurePreserving :
    MeasurePreserving (coordinates (m := m)) volume volume :=
  PiLp.volume_preserving_toLp _

/-- The coordinate version of a Euclidean domain. -/
def coordinateDomain (Ω : Set E) : Set C := coordinates ⁻¹' Ω

theorem isOpen_coordinateDomain {Ω : Set E} (hΩ : IsOpen Ω) :
    IsOpen (coordinateDomain Ω) := hΩ.preimage coordinates.continuous

/-- Zero extension followed by the volume-preserving change of coordinates. -/
def scalarL2 {Ω : Set E} (hΩ : MeasurableSet Ω) :
    DomainL2 Ω →L[ℝ] Lp ℝ 2 (volume : Measure C) :=
  (Lp.compMeasurePreservingₗᵢ ℝ coordinates coordinates_measurePreserving).toContinuousLinearMap.comp
    (zeroExtendL2 volume Ω hΩ)

theorem scalarL2_ae {Ω : Set E} (hΩ : MeasurableSet Ω) (u : DomainL2 Ω) :
    scalarL2 hΩ u =ᵐ[volume] fun x : C => Ω.indicator u (coordinates x) :=
  (Lp.coeFn_compMeasurePreserving _ coordinates_measurePreserving).trans
    (coordinates_measurePreserving.quasiMeasurePreserving.ae (zeroExtendL2_ae volume Ω hΩ u))

theorem norm_scalarL2 {Ω : Set E} (hΩ : MeasurableSet Ω) (u : DomainL2 Ω) :
    ‖scalarL2 hΩ u‖ = ‖u‖ := by
  change ‖Lp.compMeasurePreserving coordinates coordinates_measurePreserving
    (zeroExtendL2 volume Ω hΩ u)‖ = _
  rw [Lp.norm_compMeasurePreserving]
  exact norm_zeroExtendL2Linear volume Ω hΩ u

theorem scalarL2_injective {Ω : Set E} (hΩ : MeasurableSet Ω) :
    Function.Injective (scalarL2 hΩ) :=
  (AddMonoidHomClass.isometry_of_norm (scalarL2 hΩ) (norm_scalarL2 hΩ)).injective

/-- One scalar L² component inserted along a Euclidean basis vector. -/
def componentL2 (i : Fin (m + 1)) :
    Lp ℝ 2 (volume : Measure C) →L[ℝ] Lp E 2 (volume : Measure C) :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i 1)).compLpL 2 volume

theorem componentL2_ae (i : Fin (m + 1)) (u : Lp ℝ 2 (volume : Measure C)) :
    componentL2 i u =ᵐ[volume] fun x => u x • EuclideanSpace.single i 1 :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i 1)).coeFn_compLp u

theorem norm_componentL2_le (i : Fin (m + 1)) (u : Lp ℝ 2 (volume : Measure C)) :
    ‖componentL2 i u‖ ≤ ‖u‖ := by
  have h : ‖componentL2 i‖ ≤ 1 := by
    exact (ContinuousLinearMap.norm_compLpL_le _).trans_eq (by simp)
  exact ((componentL2 i).le_opNorm u).trans
    (by simpa using mul_le_mul_of_nonneg_right h (norm_nonneg u))

/-- Finite assembly of zero-extended weak derivative components. -/
def gradientL2 {Ω : Set E} (hΩ : MeasurableSet Ω) :
    (Fin (m + 1) → DomainL2 Ω) →L[ℝ] Lp E 2 (volume : Measure C) :=
  ∑ i, (componentL2 i).comp ((scalarL2 hΩ).comp (ContinuousLinearMap.proj i))

-- This finite-sum representative argument is adapted from OpenAI's
-- Weak/Elliptic/RegularDivergence.lean; only its small independent lemma is used.
private theorem coeFn_sum {F ι : Type*} [NormedAddCommGroup F]
    (s : Finset ι) (u : ι → Lp F 2 (volume : Measure C)) :
    (⇑(∑ i ∈ s, u i)) =ᵐ[volume] fun x => ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero F 2 volume
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (u i) (∑ j ∈ s, u j), ih] with x hx hy
    simpa only [Finset.sum_insert hi, Pi.add_apply, hy] using hx

theorem gradientL2_ae {Ω : Set E} (hΩ : MeasurableSet Ω)
    (u : Fin (m + 1) → DomainL2 Ω) :
    gradientL2 hΩ u =ᵐ[volume] fun x : C =>
      WithLp.toLp 2 (fun i => Ω.indicator (u i) (coordinates x)) := by
  simp only [gradientL2, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  have hc : ∀ᵐ x ∂(volume : Measure C), ∀ i,
      componentL2 i (scalarL2 hΩ (u i)) x =
        Ω.indicator (u i) (coordinates x) • EuclideanSpace.single i 1 := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [componentL2_ae i (scalarL2 hΩ (u i)), scalarL2_ae hΩ (u i)]
      with x hx hy
    rw [hx, hy]
  filter_upwards [coeFn_sum Finset.univ (fun i => componentL2 i (scalarL2 hΩ (u i))), hc]
    with x hx hi
  rw [hx]
  simp_rw [hi]
  ext j
  simp [EuclideanSpace.single, Pi.single_apply]

theorem norm_gradientL2_le {Ω : Set E} (hΩ : MeasurableSet Ω)
    (u : Fin (m + 1) → DomainL2 Ω) :
    ‖gradientL2 hΩ u‖ ≤ (m + 1 : ℝ) * ‖u‖ := by
  simp only [gradientL2, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  calc
    _ ≤ ∑ i, ‖componentL2 i (scalarL2 hΩ (u i))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (m + 1), ‖u‖ := Finset.sum_le_sum fun i _ =>
      (norm_componentL2_le i _).trans ((norm_scalarL2 hΩ _).le.trans (norm_le_pi_norm u i))
    _ = _ := by simp

/-- A continuous linear transport of the entire Sobolev graph ambient space. -/
def ambient {Ω : Set E} (hΩ : MeasurableSet Ω) : H1Ambient Ω →L[ℝ] H1Pair m :=
  ((scalarL2 hΩ).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((gradientL2 hΩ).comp (ContinuousLinearMap.snd ℝ _ _))

end PDELib.FunctionSpaces.Sobolev.OpenAIBridge
