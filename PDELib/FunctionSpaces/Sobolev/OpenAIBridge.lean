module

public import PDELib.FunctionSpaces.Sobolev.OpenAIBridgeTransport
public import PDELib.FunctionSpaces.Sobolev.ZeroTrace

/-! A concrete bridge from public `H10` to OpenAI's `H1Zero`.

The map transports the actual L² function and every actual weak partial, and
membership in the target is proved by transporting the defining compact smooth
approximants. The domain need only be open; no boundary regularity is assumed.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace PDELib.FunctionSpaces.Sobolev.OpenAIBridge
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (m + 1))
local notation "C" => CellCoordinates m
variable {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}

private theorem indicator_comp_ae {u : DomainL2 Ω} {f : E → ℝ}
    (hΩ : MeasurableSet Ω) (hf : u =ᵐ[volume.restrict Ω] f) (hs : Function.support f ⊆ Ω) :
    (fun x : C => Ω.indicator u (coordinates x)) =ᵐ[volume] fun x => f (coordinates x) := by
  have h := (ae_eq_restrict_iff_indicator_ae_eq hΩ).mp hf
  rw [indicator_eq_self.mpr hs] at h
  exact coordinates_measurePreserving.quasiMeasurePreserving.ae h

/-- A compact smooth test expressed in the finite Pi coordinates used by OpenAI. -/
def testFunction (φ : H1Test Ω) : C → ℝ := φ.toFun ∘ coordinates

theorem testFunction_smooth (φ : H1Test Ω) : ContDiff ℝ ∞ (testFunction φ) :=
  φ.smooth.comp coordinates.contDiff

theorem testFunction_compact (φ : H1Test Ω) : HasCompactSupport (testFunction φ) :=
  φ.compact.comp_homeomorph coordinates.toHomeomorph

theorem testFunction_support (φ : H1Test Ω) :
    tsupport (testFunction φ) ⊆ coordinateDomain Ω :=
  (tsupport_comp_subset_preimage φ.toFun coordinates.continuous).trans
    (preimage_mono φ.support_subset)

theorem testFunction_partial (φ : H1Test Ω) (x : C) (i : Fin (m + 1)) :
    cellGradient (testFunction φ) x i =
      (fderiv ℝ φ.toFun (coordinates x)) (EuclideanSpace.single i 1) := by
  rw [cellGradient_apply]
  change fderiv ℝ (φ.toFun ∘ coordinates) x (Pi.single i 1) = _
  rw [fderiv_comp x (φ.smooth.differentiable (by simp) _) coordinates.differentiableAt,
    coordinates.fderiv]
  rfl

/-- Transport an entire actual Sobolev graph into the global coordinate L² pair. -/
def graph (hΩ : MeasurableSet Ω) : H1 Ω →L[ℝ] H1Pair m :=
  (ambient hΩ).comp (h1Graph Ω).subtypeL

theorem graph_test (hΩ : IsOpen Ω) (φ : H1Test Ω) :
    graph hΩ.measurableSet (φ.toH1 hΩ) =
      smoothH1Pair (testFunction φ) (testFunction_smooth φ) (testFunction_compact φ) := by
  apply Prod.ext
  · apply Lp.ext
    exact ((scalarL2_ae hΩ.measurableSet (H1.toL2 (φ.toH1 hΩ))).trans
      (indicator_comp_ae hΩ.measurableSet (φ.toH1_toL2_ae hΩ)
        ((subset_tsupport _).trans φ.support_subset))).trans
      (smoothH1Pair_value_ae _ _ _).symm
  · apply Lp.ext
    have hc : ∀ᵐ x ∂(volume : Measure C), ∀ i : Fin (m + 1),
        Ω.indicator (H1.partialL2 i (φ.toH1 hΩ)) (coordinates x) =
          (fderiv ℝ φ.toFun (coordinates x)) (EuclideanSpace.single i 1) := by
      apply ae_all_iff.mpr
      intro i
      exact indicator_comp_ae hΩ.measurableSet (φ.toH1_partialL2_ae hΩ i)
        (((subset_tsupport _).trans
          (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1))).trans φ.support_subset)
    filter_upwards [gradientL2_ae hΩ.measurableSet
      (fun i => H1.partialL2 i (φ.toH1 hΩ)), hc,
      smoothH1Pair_gradient_ae (testFunction φ) (testFunction_smooth φ)
        (testFunction_compact φ)] with x hx hi hs
    change gradientL2 hΩ.measurableSet (fun i => H1.partialL2 i (φ.toH1 hΩ)) x = _
    rw [hx, hs]
    ext i
    exact (hi i).trans (testFunction_partial φ x i).symm

/-- The bridge preserves the actual function and all weak derivative coordinates. -/
def toH1Pair (hΩ : IsOpen Ω) : H10 hΩ →L[ℝ] H1Pair m :=
  (graph hΩ.measurableSet).comp (H10.toH1 hΩ)

theorem toH1Pair_value_ae (hΩ : IsOpen Ω) (u : H10 hΩ) :
    (toH1Pair hΩ u).1 =ᵐ[volume]
      fun x : C => Ω.indicator (H10.toL2 hΩ u) (coordinates x) :=
  scalarL2_ae hΩ.measurableSet _

theorem toH1Pair_gradient_ae (hΩ : IsOpen Ω) (u : H10 hΩ) :
    (toH1Pair hΩ u).2 =ᵐ[volume] fun x : C =>
      WithLp.toLp 2 (fun i => Ω.indicator (H1.partialL2 i (H10.toH1 hΩ u)) (coordinates x)) :=
  gradientL2_ae hΩ.measurableSet _

/-- On the coordinate domain the value is exactly the original representative, a.e. -/
theorem toH1Pair_value_ae_on (hΩ : IsOpen Ω) (u : H10 hΩ) :
    (toH1Pair hΩ u).1 =ᵐ[volume.restrict (coordinateDomain Ω)]
      fun x : C => H10.toL2 hΩ u (coordinates x) := by
  filter_upwards [(toH1Pair_value_ae hΩ u).filter_mono ae_restrict_le,
    ae_restrict_mem (isOpen_coordinateDomain hΩ).measurableSet] with x hx hmem
  change coordinates x ∈ Ω at hmem
  exact hx.trans (indicator_of_mem hmem _)

/-- Every coordinate of the transported gradient is the original weak partial, a.e. -/
theorem toH1Pair_gradient_ae_on (hΩ : IsOpen Ω) (u : H10 hΩ) :
    (toH1Pair hΩ u).2 =ᵐ[volume.restrict (coordinateDomain Ω)] fun x : C =>
      WithLp.toLp 2 (fun i => H1.partialL2 i (H10.toH1 hΩ u) (coordinates x)) := by
  filter_upwards [(toH1Pair_gradient_ae hΩ u).filter_mono ae_restrict_le,
    ae_restrict_mem (isOpen_coordinateDomain hΩ).measurableSet] with x hx hmem
  change coordinates x ∈ Ω at hmem
  rw [hx]
  ext i
  exact indicator_of_mem hmem (H1.partialL2 i (H10.toH1 hΩ u) : E → ℝ)

/-- Continuity carries the genuine compact-smooth closure into OpenAI's closure. -/
theorem toH1Pair_mem_H1Zero (hΩ : IsOpen Ω) (u : H10 hΩ) :
    toH1Pair hΩ u ∈ H1Zero (coordinateDomain Ω) := by
  have hm : MapsTo (graph hΩ.measurableSet)
      (PDELib.FunctionSpaces.Sobolev.smoothH1Submodule hΩ : Set (H1 Ω))
      (smoothH1Graph (coordinateDomain Ω)) := by
    rintro v ⟨φ, rfl⟩
    exact ⟨testFunction φ, testFunction_smooth φ, testFunction_compact φ,
      testFunction_support φ, (graph_test hΩ φ).symm⟩
  exact hm.closure (graph hΩ.measurableSet).continuous u.property

theorem norm_toH1Pair_value (hΩ : IsOpen Ω) (u : H10 hΩ) :
    ‖(toH1Pair hΩ u).1‖ = ‖H10.toL2 hΩ u‖ :=
  norm_scalarL2 hΩ.measurableSet _

/-- No two different public zero-boundary Sobolev classes collapse under the bridge. -/
theorem toH1Pair_injective (hΩ : IsOpen Ω) : Function.Injective (toH1Pair hΩ) := by
  intro u v huv
  apply Subtype.ext
  apply H1.toL2_injective hΩ
  exact scalarL2_injective hΩ.measurableSet (congrArg Prod.fst huv)

theorem norm_toH1Pair_le (hΩ : IsOpen Ω) (u : H10 hΩ) :
    ‖toH1Pair hΩ u‖ ≤ (m + 1 : ℝ) * ‖u‖ := by
  change max ‖scalarL2 hΩ.measurableSet (H10.toL2 hΩ u)‖
    ‖gradientL2 hΩ.measurableSet u.val.val.2‖ ≤ _
  apply max_le
  · rw [norm_scalarL2]
    have hdim : (1 : ℝ) ≤ m + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
    exact (H10.norm_toL2_le hΩ u).trans
      (by simpa using mul_le_mul_of_nonneg_right hdim (norm_nonneg u))
  · exact (norm_gradientL2_le hΩ.measurableSet _).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le u.val.val) (by positivity))

end PDELib.FunctionSpaces.Sobolev.OpenAIBridge
