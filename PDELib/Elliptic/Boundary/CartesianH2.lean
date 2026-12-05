module

/-
Copyright (c) 2026 PDELib contributors. SPDX-License-Identifier: Apache-2.0
New assembly of the attributed curved-coordinate boundary estimate with the
proved nonzero-trace weak coordinate chain rule and local operator product rule.
-/

public import PDELib.Elliptic.Boundary.CurvedWeakH2
public import PDELib.FunctionSpaces.WeakDerivative.CoordinatePullbackVector
public import PDELib.FunctionSpaces.WeakDerivative.LocalOperator

/-! Genuine local H2 regularity in the original Cartesian coordinates.

The weak Dirichlet solution has arbitrary L2 forcing. Its gradient need not have
zero trace: the coordinate change for that field uses the general W1,2 chain
rule. The conclusion gives actual global L2 representatives of each Cartesian
weak derivative on a neighborhood intersected with the original domain.
No classical differentiability or higher weak derivative of the solution is an
input. The coefficients and a regular defining function are smooth, as in the
underlying curved-coordinate boundary theorem. No quantitative H2 norm estimate
is claimed here.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak
open PDELib.FunctionSpaces.WeakDerivative

namespace PDELib.Elliptic.Boundary

variable {m : ℕ}

/-- L2 forcing gives all Cartesian weak second derivatives locally up to a
regular smooth zero-Dirichlet boundary. The derivative representatives are
actual L2 classes and the weak identities hold on the original physical domain. -/
theorem curved_dirichlet_local_cartesianH2
    (r : CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {W : Set (CellCoordinates m)} (hW : IsOpen W)
    (hell : ∀ z ∈ W, ∀ v, lam * ‖v‖^2 ≤ inner ℝ (A z v) v)
    (p : H1Pair m) (hp : p ∈ H1Zero {z | r z < 0})
    (f : Lp ℝ 2 (volume : Measure (CellCoordinates m)))
    (he : WeakDivergenceEquation (W ∩ {z | r z < 0}) (fun z => A z (p.2 z)) f)
    {x : CellCoordinates m} (hx : x ∈ W) (hrx : r x = 0)
    (hreg : fderiv ℝ r x ≠ 0) :
    ∃ N : Set (CellCoordinates m), IsOpen N ∧ x ∈ N ∧ N ⊆ W ∧
      ∀ j : Fin (m + 1), ∃ d : Lp (CellVectors m) 2 (volume : Measure (CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume ({z | r z < 0} ∩ N)
          (Pi.single j 1) p.2 d := by
  obtain ⟨k, U, V, G, P, O, q, hU, hV, hUb, hVb, _, hxV, hVW, hG, hP, _, hPx,
    hGU, hPV, hPG, hGP, hlevel, hO, h0O, hOU, _, hqeq, hder⟩ :=
    curved_dirichlet_local_coordinateH2 r hr A hA hlam hW hell p hp f he hx hrx hreg
  choose d hd using hder
  let H : Set (CellCoordinates m) := {y | 0 < y k}
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_apply k)
  let V₀ := V ∩ P ⁻¹' O
  have hV₀ : IsOpen V₀ := hV.inter (hO.preimage hP.continuous)
  have hxV₀ : x ∈ V₀ := ⟨hxV, by simpa only [mem_preimage, hPx] using h0O⟩
  have hP₀ : MapsTo P V₀ O := fun _ hz => hz.2
  have hG₀ : MapsTo G O V₀ := by
    intro y hy
    exact ⟨hGU (hOU hy), by simpa only [mem_preimage, hPG y (hOU hy)] using hy⟩
  have hd₀ (i) : HasWeakDirectionalDerivativeOn volume (O ∩ H)
      (Pi.single i 1) q.2 (d i) := by
    simpa only [H, inter_comm] using hd i
  obtain ⟨N₀, v, hN₀, hxN₀, hN₀V₀, hveq, hvder⟩ :=
    exists_local_chart_weak_derivatives hV₀ hO hH
      (hVb.subset inter_subset_left) (hUb.subset hOU) hP hG hP₀ hG₀
      (fun z hz => hGP z hz.1) (fun y hy => hPG y (hOU hy))
      q.2 (fun i => d i) (Lp.memLp q.2) (fun i => Lp.memLp (d i)) hd₀ hxV₀
  choose e heder heformula using hvder
  obtain ⟨N, v', hN, hxN, hNN₀, hv'eq, hv'der⟩ :=
    exists_local_operator_weak_derivatives volume hN₀ hxN₀ (chartGradientMap P)
      ((contDiff_chartGradientMap hP).of_le (by simp)) v (fun i => Pi.single i 1) e heder
  have hNV (z) (hz : z ∈ N) : z ∈ V := (hN₀V₀ (hNN₀ hz)).1
  have hNPO (z) (hz : z ∈ N) : P z ∈ O := (hN₀V₀ (hNN₀ hz)).2
  have hdom : P ⁻¹' H ∩ N = {z | r z < 0} ∩ N := by
    ext z
    constructor
    · intro hz
      have hl := hlevel (P z) (hPV (hNV z hz.2))
      rw [hGP z (hNV z hz.2)] at hl
      exact ⟨by change r z < 0; have hh : 0 < (P z) k := hz.1; linarith, hz.2⟩
    · intro hz
      have hl := hlevel (P z) (hPV (hNV z hz.2))
      rw [hGP z (hNV z hz.2)] at hl
      refine ⟨?_, hz.2⟩
      change 0 < (P z) k
      have hh : r z < 0 := hz.1
      linarith
  have hmeasure := chart_quasiMeasurePreserving volume hV hU hUb hP.continuous
    (hG.of_le (by simp)) hPV hGU hGP hPG
  have hqphysical := (ae_restrict_iff' hV.measurableSet).mp (hmeasure.ae hqeq)
  have hv'p : ∀ᵐ z ∂volume, z ∈ N → v' z = p.2 z := by
    filter_upwards [hv'eq, hveq, hqphysical] with z hz hv hq
    intro hzN
    rw [hz hzN, hv (hNN₀ hzN), (hq (hNV z hzN) (hNPO z hzN)).2,
      hGP z (hNV z hzN)]
    have hinv := chartGradientMap_inverse hU hV (hG.of_le (by simp))
      (hP.of_le (by simp)) hGU hPG hGP (hPV (hNV z hzN))
    rw [hGP z (hNV z hzN)] at hinv
    exact congrArg (fun T => T (p.2 z)) hinv
  refine ⟨N, hN, hxN, fun z hz => hVW (hNV z hz), ?_⟩
  intro j
  obtain ⟨dj, hdj, _⟩ := hv'der j
  rw [hdom] at hdj
  refine ⟨dj, hdj.congr_on volume ?_ (Eventually.of_forall (fun _ _ => rfl))⟩
  filter_upwards [hv'p] with z hz
  exact fun hzN => hz hzN.2

end PDELib.Elliptic.Boundary
