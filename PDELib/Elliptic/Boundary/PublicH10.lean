module

public import PDELib.FunctionSpaces.Sobolev.OpenAIBridge
public import PDELib.Elliptic.Boundary.CartesianH2

/-!
# Weak boundary equations for the public H10 space

The gradient below consists of the actual public weak partial derivatives.
The finite Pi coordinates are related to the public Euclidean domain by the
explicit volume-preserving linear equivalence `OpenAIBridge.coordinates`.
The weak equation uses these representatives directly; callers do not need
to supply a second Sobolev element or a separate `H1Zero` hypothesis.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak
open PDELib.FunctionSpaces.Sobolev

namespace PDELib.Elliptic.Boundary

variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}

/-- Actual public weak partials in the fixed volume-preserving coordinate equivalence. -/
def publicH10Gradient (hΩ : IsOpen Ω) (u : H10 hΩ) : CellCoordinates m → CellVectors m :=
  fun x => WithLp.toLp 2
    (fun i => H1.partialL2 i (H10.toH1 hΩ u) (OpenAIBridge.coordinates x))

/-- The weak divergence equation stated directly on public H10 representatives. -/
def PublicH10Equation (hΩ : IsOpen Ω) (u : H10 hΩ)
    (W : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (f : CellCoordinates m → ℝ) : Prop :=
  WeakDivergenceEquation (W ∩ OpenAIBridge.coordinateDomain Ω)
    (fun x => A x (publicH10Gradient hΩ u x)) f

/-- The public equation is equivalent to the native equation of the proved bridge. -/
theorem publicH10Equation_iff (hΩ : IsOpen Ω) (u : H10 hΩ)
    (W : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (f : CellCoordinates m → ℝ) :
    PublicH10Equation hΩ u W A f ↔
      WeakDivergenceEquation (W ∩ OpenAIBridge.coordinateDomain Ω)
        (fun x => A x ((OpenAIBridge.toH1Pair hΩ u).2 x)) f := by
  have hg : ∀ᵐ x ∂volume, x ∈ OpenAIBridge.coordinateDomain Ω →
      (OpenAIBridge.toH1Pair hΩ u).2 x = publicH10Gradient hΩ u x :=
    (ae_restrict_iff' (OpenAIBridge.isOpen_coordinateDomain hΩ).measurableSet).mp
      (OpenAIBridge.toH1Pair_gradient_ae_on hΩ u)
  constructor
  · intro he
    apply weakEquation_congr_on he Subset.rfl
    · filter_upwards [hg] with x hx
      intro hxW
      rw [hx hxW.2]
    · exact Eventually.of_forall (fun _ _ => rfl)
  · intro he
    apply weakEquation_congr_on he Subset.rfl
    · filter_upwards [hg] with x hx
      intro hxW
      rw [hx hxW.2]
    · exact Eventually.of_forall (fun _ _ => rfl)

/-- Boundary H2 regularity with public H10 input and actual public weak partials
in the conclusion. The only coordinate conversion is the fixed linear equivalence
between Euclidean vectors and their components, not a boundary-flattening chart. -/
theorem curved_H10_local_cartesianH2
    (hΩ : IsOpen Ω) (u : H10 hΩ)
    (r : CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (hdom : OpenAIBridge.coordinateDomain Ω = {z | r z < 0})
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {W : Set (CellCoordinates m)} (hW : IsOpen W)
    (hell : ∀ z ∈ W, ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ (A z v) v)
    (f : Lp ℝ 2 (volume : Measure (CellCoordinates m)))
    (he : PublicH10Equation hΩ u W A f)
    {x : CellCoordinates m} (hx : x ∈ W) (hrx : r x = 0)
    (hreg : fderiv ℝ r x ≠ 0) :
    ∃ N : Set (CellCoordinates m), IsOpen N ∧ x ∈ N ∧ N ⊆ W ∧
      ∀ j : Fin (m + 1), ∃ d : Lp (CellVectors m) 2 (volume : Measure (CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume (OpenAIBridge.coordinateDomain Ω ∩ N)
          (Pi.single j 1) (publicH10Gradient hΩ u) d := by
  have hp := OpenAIBridge.toH1Pair_mem_H1Zero hΩ u
  have he' := (publicH10Equation_iff hΩ u W A f).mp he
  rw [hdom] at hp he'
  obtain ⟨N, hN, hxN, hNW, hd⟩ := curved_dirichlet_local_cartesianH2
    r hr A hA hlam hW hell (OpenAIBridge.toH1Pair hΩ u) hp f he' hx hrx hreg
  refine ⟨N, hN, hxN, hNW, ?_⟩
  intro j
  obtain ⟨d, hder⟩ := hd j
  rw [← hdom] at hder
  refine ⟨d, hder.congr_on volume ?_ (Eventually.of_forall (fun _ _ => rfl))⟩
  have hg := (ae_restrict_iff' (OpenAIBridge.isOpen_coordinateDomain hΩ).measurableSet).mp
    (OpenAIBridge.toH1Pair_gradient_ae_on hΩ u)
  filter_upwards [hg] with z hz
  exact fun hzN => hz hzN.1

end PDELib.Elliptic.Boundary
