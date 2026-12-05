module

/-
Copyright (c) 2026 PDELib contributors. SPDX-License-Identifier: Apache-2.0
New weak chain rule assembled from the attributed OpenAI change-of-variables,
test-density and L2 transport interfaces, together with the proved Piola frame.
-/

public import PDELib.FunctionSpaces.WeakDerivative.CoordinatePullbackAlgebra
public import PDELib.FunctionSpaces.WeakDerivative.CoordinatePullbackFrame
public import PDELib.FunctionSpaces.WeakDerivative.CoordinateL2

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak

namespace PDELib.FunctionSpaces.WeakDerivative

variable {m : ℕ}

/-- Local weak chain rule through a bounded smooth chart, for an arbitrary
scalar W1,2 function. The function and its coordinate derivatives are actual L2
fields; no zero-trace condition is imposed. The zero extension is only a choice
of global L2 representative, and the derivative is asserted on the open chart
preimage of the original weak-derivative domain. -/
theorem hasWeakDirectionalDerivativeOn_comp_chart
    {U V Ω : Set (CellCoordinates m)}
    (hU : IsOpen U) (hV : IsOpen V) (hΩ : IsOpen Ω)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    {G P : CellCoordinates m → CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ x ∈ V, G (P x) = x)
    (w : CellCoordinates m → ℝ) (hw : ContDiff ℝ ∞ w)
    (hJ : ∀ y ∈ U, w y = |(fderiv ℝ G y).det|)
    (u : CellCoordinates m → ℝ) (g : Fin (m + 1) → CellCoordinates m → ℝ)
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, HasWeakDirectionalDerivativeOn volume (V ∩ Ω) (Pi.single i 1) u (g i))
    (k : Fin (m + 1)) :
    HasWeakDirectionalDerivativeOn volume (U ∩ G ⁻¹' Ω) (Pi.single k 1)
      (U.indicator (fun y => u (G y)))
      (U.indicator (fun y => ∑ i, (fderiv ℝ G y (Pi.single k 1)) i * g i (G y))) := by
  classical
  let U₀ := U ∩ G ⁻¹' Ω
  let V₀ := V ∩ Ω
  have hU₀ : IsOpen U₀ := hU.inter (hΩ.preimage hG.continuous)
  have hV₀ : IsOpen V₀ := hV.inter hΩ
  have hG₀ : MapsTo G U₀ V₀ := fun y hy => ⟨hGU hy.1, hy.2⟩
  have hP₀ : MapsTo P V₀ U₀ := by
    intro x hx
    exact ⟨hPV hx.1, by simpa only [mem_preimage, hGP x hx.1] using hx.2⟩
  let u₀ := U.indicator (fun y => u (G y))
  let g₀ (i : Fin (m + 1)) := U.indicator (fun y => g i (G y))
  let f (i : Fin (m + 1)) (y : CellCoordinates m) := w y * g₀ i y
  let a := pullbackFrameCoefficient G P w k
  let B := pullbackFrame G P w
  have hu₀ : MemLp u₀ 2 volume :=
    memLp_indicator_comp_chart volume hU hV hVb hG.continuous (hP.of_le (by simp))
      hGU hPV hPG hGP hu
  have hg₀ (i) : MemLp (g₀ i) 2 volume :=
    memLp_indicator_comp_chart volume hU hV hVb hG.continuous (hP.of_le (by simp))
      hGU hPV hPG hGP (hg i)
  have hgzero (i) : ∀ᵐ y ∂volume, y ∉ U → g₀ i y = 0 :=
    Eventually.of_forall (fun y hy => indicator_of_notMem hy _)
  have hf (i) : MemLp (f i) 2 volume := by
    simpa only [smul_eq_mul] using memLp_smul_of_ae_zero_off volume hUb w hw.continuous
      (hg₀ i) (hgzero i)
  have hfzero (i) : ∀ᵐ y ∂volume, y ∉ U → f i y = 0 :=
    Eventually.of_forall (fun y hy => by simp only [f, g₀, indicator_of_notMem hy, mul_zero])
  have ha (i) : ContDiff ℝ ∞ (a i) := contDiff_pullbackFrameCoefficient hG hP hw k i
  have hB (i) : ContDiff ℝ ∞ (B i) := contDiff_pullbackFrame hG hP hw i
  have haf (i) : MemLp (fun y => a i y * f i y) 2 volume := by
    simpa only [smul_eq_mul] using memLp_smul_of_ae_zero_off volume hUb (a i)
      (ha i).continuous (hf i) (hfzero i)
  have hsum : MemLp (fun y => ∑ i, a i y * f i y) 2 volume :=
    memLp_finsetSum Finset.univ (fun i _ => haf i)
  have hframe (y) (hy : y ∈ U) : ∑ i, a i y • B i y = Pi.single k 1 :=
    pullbackFrame_decomposition hU hG hP hPG hJ k hy
  have hcancel := finite_frame_cancellation hU a B
    (fun i => (ha i).differentiable (by simp))
    (fun i j => ((contDiff_apply ℝ (fun _ : Fin (m + 1) => ℝ) j).comp
      (hB i)).differentiable (by simp)) (Pi.single k 1) hframe
    (fun i => piola_column_divergence_eq_zero hU hV hVb hG hP hGU hPV hPG hGP
      (hw.of_le (by simp)) hJ (Pi.single i 1))
  have hflux (i) : WeakFluxEquation volume U₀ (fun y => u₀ y • B i y) (fun y => -f i y) := by
    have hraw : WeakFluxEquation volume V₀ (fun x => u x • Pi.single i 1)
        (fun x => -g i x) := by
      intro φ hφ hs hsub
      have hh := (hd i).scalar_identity volume φ (hφ.of_le (by simp)) hs hsub
      simp only [map_smul, smul_eq_mul, neg_mul, integral_neg]
      linarith
    have hpull := hraw.pullback volume hU₀ hV₀ (hVb.subset inter_subset_left)
      hG hP hG₀ hP₀ (fun y hy => hPG y hy.1) (fun x hx => hGP x hx.1)
    apply weakFluxEquation_congr_on volume hpull
    · exact Eventually.of_forall (fun y hy => by
        simp only [u₀, indicator_of_mem hy.1, B, pullbackFrame, map_smul, smul_smul, hJ y hy.1]
        rw [mul_comm])
    · exact Eventually.of_forall (fun y hy => by
        simp only [f, g₀, indicator_of_mem hy.1, hJ y hy.1, mul_neg])
  have hweak := weak_derivative_of_flux_frame volume hU₀ a B ha
    (fun i => (hB i).of_le (by simp)) (Pi.single k 1)
    (fun y hy => hframe y hy.1) (fun y hy => hcancel y hy.1) u₀ f hu₀ hf hsum hflux
  have hformula : (fun y => ∑ i, a i y * f i y) =
      U.indicator (fun y => ∑ i, (fderiv ℝ G y (Pi.single k 1)) i * g i (G y)) := by
    funext y
    by_cases hy : y ∈ U
    · simp only [f, g₀, indicator_of_mem hy]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, pullbackFrameCoefficient_weight hU hG hP hPG hJ k i hy]
    · simp only [f, g₀, indicator_of_notMem hy, mul_zero, Finset.sum_const_zero]
  rw [hformula] at hweak
  exact hweak

end PDELib.FunctionSpaces.WeakDerivative
