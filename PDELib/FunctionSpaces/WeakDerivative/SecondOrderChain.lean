module

public import PDELib.FunctionSpaces.WeakDerivative.CoordinatePullbackVector
public import PDELib.FunctionSpaces.WeakDerivative.LocalOperator

/-! The explicit second-order weak chain formula for a transformed gradient.

For a field u with weak derivatives g, the transformed gradient is
`chartGradientMap G * (u composed with G)`. Its weak derivative has both the
transported Hessian term and the derivative-of-chart-gradient term. The result
constructs actual L2 representatives locally, including at boundary points.
No zero-trace condition on the gradient field is required.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak

namespace PDELib.FunctionSpaces.WeakDerivative

variable {m : ℕ}

/-- The two-term weak Hessian chain formula, with actual local L2 witnesses. -/
theorem exists_local_chart_gradient_weak_derivatives
    {U V Ω : Set (CellCoordinates m)}
    (hU : IsOpen U) (hV : IsOpen V) (hΩ : IsOpen Ω)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    {G P : CellCoordinates m → CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ x ∈ V, G (P x) = x)
    (u : CellCoordinates m → CellVectors m)
    (g : Fin (m + 1) → CellCoordinates m → CellVectors m)
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, HasWeakDirectionalDerivativeOn volume (V ∩ Ω) (Pi.single i 1) u (g i))
    {x₀ : CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ (N : Set (CellCoordinates m)) (v : Lp (CellVectors m) 2 volume),
      IsOpen N ∧ x₀ ∈ N ∧ N ⊆ U ∧
      (∀ᵐ x ∂volume, x ∈ N → v x = chartGradientMap G x (u (G x))) ∧
      (∀ k, ∃ d : Lp (CellVectors m) 2 volume,
        HasWeakDirectionalDerivativeOn volume (G ⁻¹' Ω ∩ N) (Pi.single k 1) v d ∧
        (∀ᵐ x ∂volume, x ∈ N →
          d x = chartGradientMap G x
              (∑ i, (fderiv ℝ G x (Pi.single k 1)) i • g i (G x)) +
            fderiv ℝ (chartGradientMap G) x (Pi.single k 1) (u (G x)))) := by
  obtain ⟨W, w, hW, hxW, hWU, hweq, hwder⟩ :=
    exists_local_chart_weak_derivatives hU hV hΩ hUb hVb hG hP hGU hPV hPG hGP
      u g hu hg hd hx₀
  choose e he heq using hwder
  obtain ⟨N, v, hN, hxN, hNW, hveq, hvder⟩ :=
    exists_local_operator_weak_derivatives volume hW hxW (chartGradientMap G)
      ((contDiff_chartGradientMap hG).of_le (by simp)) w (fun k => Pi.single k 1) e he
  refine ⟨N, v, hN, hxN, hNW.trans hWU, ?_, ?_⟩
  · filter_upwards [hveq, hweq] with x hv hw
    intro hxN
    rw [hv hxN, hw (hNW hxN)]
  · intro k
    obtain ⟨d, hd, hdeq⟩ := hvder k
    refine ⟨d, hd, ?_⟩
    filter_upwards [hdeq, heq k, hweq] with x hdx hex hwx
    intro hxN
    rw [hdx hxN, hex (hNW hxN), hwx (hNW hxN)]

end PDELib.FunctionSpaces.WeakDerivative
