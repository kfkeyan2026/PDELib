module

/- Copyright (c) 2026 PDELib contributors. SPDX-License-Identifier: Apache-2.0 -/

public import PDELib.FunctionSpaces.WeakDerivative.CoordinateL2
public import PDELib.FunctionSpaces.WeakDerivative.CoordinatePullback
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.Weak.Vector
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.Weak.NormalComponents
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.Chart.Ellipticity

/-! Vector-valued L2 coordinate transport and weak chain rules. No zero-trace
condition is imposed on the field being transported. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak

namespace PDELib.FunctionSpaces.WeakDerivative

variable {m : ℕ}

/-- The actual finite coordinate chain-rule expression belongs to L2 after
localization to a bounded chart. The transported fields may be vector valued. -/
theorem memLp_indicator_chart_derivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Set (CellCoordinates m)} (hU : IsOpen U) (hV : IsOpen V)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    {G P : CellCoordinates m → CellCoordinates m}
    (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ x ∈ V, G (P x) = x)
    (g : Fin (m + 1) → CellCoordinates m → F)
    (hg : ∀ i, MemLp (g i) 2 volume) (k : Fin (m + 1)) :
    MemLp (U.indicator (fun y => ∑ i,
      (fderiv ℝ G y (Pi.single k 1)) i • g i (G y))) 2 volume := by
  classical
  have ht (i : Fin (m + 1)) :
      MemLp (fun y => (fderiv ℝ G y (Pi.single k 1)) i •
        U.indicator (fun z => g i (G z)) y) 2 volume := by
    apply memLp_smul_of_ae_zero_off volume hUb
      (fun y => (fderiv ℝ G y (Pi.single k 1)) i)
    · exact (continuous_apply i).comp
        ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    · exact memLp_indicator_comp_chart volume hU hV hVb hG.continuous hP
        hGU hPV hPG hGP (hg i)
    · exact Eventually.of_forall fun y hy => indicator_of_notMem hy _
  have hs := memLp_finsetSum Finset.univ (fun i _ => ht i)
  convert hs using 1
  ext y
  by_cases hy : y ∈ U
  · simp only [indicator_of_mem hy]
  · simp only [indicator_of_notMem hy, smul_zero, Finset.sum_const_zero]

/-- The weak coordinate chain rule for Euclidean-valued L2 fields. It applies
to gradients as fields in their own right, without requiring their trace to vanish. -/
theorem hasWeakDirectionalDerivativeOn_comp_chart_vector
    {U V Ω : Set (CellCoordinates m)}
    (hU : IsOpen U) (hV : IsOpen V) (hΩ : IsOpen Ω)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    {G P : CellCoordinates m → CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ x ∈ V, G (P x) = x)
    (w : CellCoordinates m → ℝ) (hw : ContDiff ℝ ∞ w)
    (hJ : ∀ y ∈ U, w y = |(fderiv ℝ G y).det|)
    (u : CellCoordinates m → CellVectors m)
    (g : Fin (m + 1) → CellCoordinates m → CellVectors m)
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, HasWeakDirectionalDerivativeOn volume (V ∩ Ω) (Pi.single i 1) u (g i))
    (k : Fin (m + 1)) :
    HasWeakDirectionalDerivativeOn volume (U ∩ G ⁻¹' Ω) (Pi.single k 1)
      (U.indicator (fun y => u (G y)))
      (U.indicator (fun y => ∑ i, (fderiv ℝ G y (Pi.single k 1)) i • g i (G y))) := by
  classical
  apply HasWeakDirectionalDerivativeOn.of_scalar_components
    (memLp_indicator_comp_chart volume hU hV hVb hG.continuous (hP.of_le (by simp))
      hGU hPV hPG hGP hu)
    (memLp_indicator_chart_derivative hU hV hUb hVb (hG.of_le (by simp))
      (hP.of_le (by simp)) hGU hPV hPG hGP g hg k)
  intro j
  have hs := hasWeakDirectionalDerivativeOn_comp_chart hU hV hΩ hUb hVb hG hP
    hGU hPV hPG hGP w hw hJ (fun x => u x j) (fun i x => g i x j)
    (memLp_cell_component hu j) (fun i => memLp_cell_component (hg i) j)
    (fun i => (hd i).scalar_component j) k
  have huEq : (fun x => (U.indicator (fun y => u (G y)) x) j) =
      U.indicator (fun y => u (G y) j) := by
    funext x
    by_cases hx : x ∈ U
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, PiLp.zero_apply]
  have hgEq : (fun x =>
      (U.indicator (fun y => ∑ i, (fderiv ℝ G y (Pi.single k 1)) i • g i (G y)) x) j) =
      U.indicator (fun y => ∑ i, (fderiv ℝ G y (Pi.single k 1)) i * g i (G y) j) := by
    funext x
    by_cases hx : x ∈ U
    · simp only [indicator_of_mem hx]
      change (WithLp.ofLp (∑ i, (fderiv ℝ G x (Pi.single k 1)) i • g i (G x))) j = _
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul]
    · simp only [indicator_of_notMem hx, PiLp.zero_apply]
  rw [huEq, hgEq]
  exact hs

/-- Around every point of a genuine bounded chart, an arbitrary vector-valued
W1,2 field has a composed L2 representative and actual L2 weak derivatives.
The smooth Jacobian density is constructed locally, rather than supplied as an
extra assumption. The point may lie on the boundary of the weak-derivative domain. -/
theorem exists_local_chart_weak_derivatives
    {U V Ω : Set (CellCoordinates m)}
    (hU : IsOpen U) (hV : IsOpen V) (hΩ : IsOpen Ω)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    {G P : CellCoordinates m → CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (_hPV : MapsTo P V U)
    (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ x ∈ V, G (P x) = x)
    (u : CellCoordinates m → CellVectors m)
    (g : Fin (m + 1) → CellCoordinates m → CellVectors m)
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, HasWeakDirectionalDerivativeOn volume (V ∩ Ω) (Pi.single i 1) u (g i))
    {x₀ : CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ (W : Set (CellCoordinates m)) (v : Lp (CellVectors m) 2 volume),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      (∀ᵐ x ∂volume, x ∈ W → v x = u (G x)) ∧
      (∀ k, ∃ d : Lp (CellVectors m) 2 volume,
        HasWeakDirectionalDerivativeOn volume (G ⁻¹' Ω ∩ W) (Pi.single k 1) v d ∧
        (∀ᵐ x ∂volume, x ∈ W →
          d x = ∑ i, (fderiv ℝ G x (Pi.single k 1)) i • g i (G x))) := by
  classical
  obtain ⟨W, w, _, hW, hxW, hWU, hw, _, hJ⟩ :=
    exists_smooth_positive_chartWeight hU hG hP hPG hx₀
  let V₀ := V ∩ P ⁻¹' W
  have hV₀ : IsOpen V₀ := hV.inter (hW.preimage hP.continuous)
  have hWb : Bornology.IsBounded W := hUb.subset hWU
  have hV₀b : Bornology.IsBounded V₀ := hVb.subset inter_subset_left
  have hGW : MapsTo G W V₀ := by
    intro x hx
    exact ⟨hGU (hWU hx), by simpa only [mem_preimage, hPG x (hWU hx)] using hx⟩
  have hPV₀ : MapsTo P V₀ W := fun _ hx => hx.2
  have hPGW : ∀ y ∈ W, P (G y) = y := fun y hy => hPG y (hWU hy)
  have hGP₀ : ∀ x ∈ V₀, G (P x) = x := fun x hx => hGP x hx.1
  have huW : MemLp (W.indicator (fun y => u (G y))) 2 volume :=
    memLp_indicator_comp_chart volume hW hV₀ hV₀b hG.continuous (hP.of_le (by simp))
      hGW hPV₀ hPGW hGP₀ hu
  let v : Lp (CellVectors m) 2 volume := huW.toLp (W.indicator (fun y => u (G y)))
  have hv : v =ᵐ[volume] W.indicator (fun y => u (G y)) := huW.coeFn_toLp
  refine ⟨W, v, hW, hxW, hWU, ?_, ?_⟩
  · filter_upwards [hv] with x hx
    intro hxW
    simpa only [indicator_of_mem hxW] using hx
  · intro k
    let D := W.indicator (fun y => ∑ i, (fderiv ℝ G y (Pi.single k 1)) i • g i (G y))
    have hD : MemLp D 2 volume := memLp_indicator_chart_derivative hW hV₀ hWb hV₀b
      (hG.of_le (by simp)) (hP.of_le (by simp)) hGW hPV₀ hPGW hGP₀ g hg k
    let d : Lp (CellVectors m) 2 volume := hD.toLp D
    have hdeq : d =ᵐ[volume] D := hD.coeFn_toLp
    have hd₀ (i) : HasWeakDirectionalDerivativeOn volume (V₀ ∩ Ω)
        (Pi.single i 1) u (g i) :=
      (hd i).mono volume (fun _ hx => ⟨hx.1.1, hx.2⟩)
    have hraw := hasWeakDirectionalDerivativeOn_comp_chart_vector hW hV₀ hΩ hWb hV₀b
      hG hP hGW hPV₀ hPGW hGP₀ w hw (fun y hy => (hJ y hy).2) u g hu hg hd₀ k
    have hraw' : HasWeakDirectionalDerivativeOn volume (G ⁻¹' Ω ∩ W)
        (Pi.single k 1) (W.indicator (fun y => u (G y))) D := by
      simpa only [inter_comm] using hraw
    refine ⟨d, hraw'.congr_on volume ?_ ?_, ?_⟩
    · filter_upwards [hv] with x hx
      exact fun _ => hx.symm
    · filter_upwards [hdeq] with x hx
      exact fun _ => hx.symm
    · filter_upwards [hdeq] with x hx
      intro hxW
      simpa only [D, indicator_of_mem hxW] using hx

end PDELib.FunctionSpaces.WeakDerivative
