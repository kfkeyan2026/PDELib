module

public import PDELib.Elliptic.Boundary.CurvedChartH2
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.SmoothChart
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.Chart.AE

/-!
# L2-forcing H2 regularity in an automatically constructed curved-boundary chart

The input is a genuine H1Zero weak Dirichlet solution on `{r < 0}`, with smooth
defining function and coefficients and an L2 forcing. A bounded smooth flattening
chart and its inverse are constructed from `fderiv r x != 0`. The actual H1
pullback agrees with the solution and its transformed gradient on a neighborhood;
every coordinate weak derivative of that gradient is then proved to be in L2.

The H2 conclusion is explicitly in the constructed chart. This file does not
claim that the second-derivative pullback to the original Cartesian coordinates
has been proved. There is no smoothness assumption on the forcing or on the weak
solution, and no higher weak derivative or prechosen chart is an input.

This new assembly adapts the localization and flattening proof from OpenAI/math
CurvedRegularity.lean (commit 4eaee87548250b2682affda7d05d947c05554bae), Apache-2.0,
and uses its genuine halfspace L2 boundary estimates through CurvedChartH2.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak

namespace PDELib.Elliptic.Boundary

variable {m : ℕ}

/-- Genuine weak Dirichlet regularity for L2 forcing at a regular curved
boundary, expressed by actual L2 weak second derivatives in a constructed chart. -/
theorem curved_dirichlet_local_coordinateH2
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
    ∃ (k : Fin (m + 1)) (U V : Set (CellCoordinates m))
      (G P : CellCoordinates m → CellCoordinates m)
      (O : Set (CellCoordinates m)) (q : H1Pair m),
      IsOpen U ∧ IsOpen V ∧ Bornology.IsBounded U ∧ Bornology.IsBounded V ∧
      0 ∈ U ∧ x ∈ V ∧ V ⊆ W ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = x ∧ P x = 0 ∧
      MapsTo G U V ∧ MapsTo P V U ∧
      (∀ y ∈ U, P (G y) = y) ∧ (∀ z ∈ V, G (P z) = z) ∧
      (∀ y ∈ U, r (G y) = -y k) ∧
      IsOpen O ∧ 0 ∈ O ∧ O ⊆ U ∧ q ∈ H1Zero {y | 0 < y k} ∧
      (∀ᵐ y ∂volume, y ∈ O → q.1 y = p.1 (G y) ∧
        q.2 y = chartGradientMap G y (p.2 (G y))) ∧
      (∀ j : Fin (m + 1), ∃ d : Lp (CellVectors m) 2 (volume : Measure (CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume ({y | 0 < y k} ∩ O)
          (Pi.single j 1) q.2 d) := by
  obtain ⟨k, U, V, G, P, hU, hV, hUb, hVb, h0U, hxV, hG, hP, hG0, hPx,
    hGU, hPV, hPG, hGP, hlevel⟩ := exists_smooth_boundary_chart r hr x hreg
  let U₀ := U ∩ G ⁻¹' W
  let V₀ := V ∩ W
  have hU₀ : IsOpen U₀ := hU.inter (hW.preimage hG.continuous)
  have hV₀ : IsOpen V₀ := hV.inter hW
  have hxV₀ : x ∈ V₀ := ⟨hxV, hx⟩
  have h0U₀ : (0 : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m) ∈ U₀ := ⟨h0U, by simpa only [mem_preimage, hG0] using hx⟩
  have hG₀ : MapsTo G U₀ V₀ := fun _ hy => ⟨hGU hy.1, hy.2⟩
  have hP₀ : MapsTo P V₀ U₀ := by
    intro z hz
    exact ⟨hPV hz.1, by simpa only [mem_preimage, hGP z hz.1] using hz.2⟩
  have hflat : ∀ y ∈ U₀, G y ∈ {z | r z < 0} ↔ 0 < y k := by
    intro y hy
    have hh := hlevel y hy.1
    rw [hrx, sub_zero] at hh
    change r (G y) < 0 ↔ _
    rw [hh]
    exact neg_neg_iff_pos
  obtain ⟨η, W₀, hW₀, hxW₀, hW₀V₀, hη, hηs, hηsub, hηrange, hηone⟩ :=
    exists_cutoff_with_open_plateau hV₀ hxV₀
  have hηM : ∀ z, |η z| ≤ 1 := by
    intro z
    rw [abs_of_nonneg (hηrange z).1]
    exact (hηrange z).2
  obtain ⟨K, hK⟩ := (hasCompactSupport_cellGradient hηs).exists_bound_of_continuous
    (PDELib.External.OpenAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by simp)))
  let p' := cutoffH1Pair η (hη.of_le (by simp)) hηM hK p
  have hp' : p' ∈ H1Zero (V₀ ∩ {z | r z < 0}) :=
    PDELib.External.OpenAI.Analysis.PDE.Weak.H1Zero.cutoff hp η hη hηM hK (fun z hz => ⟨hηsub hz.1, hz.2⟩)
  have hp'eq := PDELib.External.OpenAI.Analysis.PDE.Variational.cutoffH1Pair_eq_on W₀ hW₀ η (hη.of_le (by simp)) hηM hK hηone p
  have hΩ : IsOpen {z | r z < 0} := isOpen_lt hr.continuous continuous_const
  have he' : WeakDivergenceEquation (W₀ ∩ {z | r z < 0}) (fun z => A z (p'.2 z)) f := by
    apply PDELib.External.OpenAI.Analysis.PDE.Variational.weakEquation_congr_on he (fun (z : CellCoordinates m) (hz : z ∈ W₀ ∩ {z | r z < 0}) => ⟨(hW₀V₀ hz.1).2, hz.2⟩)
    · filter_upwards [hp'eq] with z hz
      intro hzW
      rw [(hz hzW.1).2]
    · exact Eventually.of_forall (fun _ _ => rfl)
  obtain ⟨O, q, hO, h0O, hOU₀, hGO, hq, hqeq, hder⟩ :=
    chart_weak_solution_coordinateH2 k hU₀ hV₀ hΩ hW₀
      (hUb.subset inter_subset_left) (hVb.subset inter_subset_left) hG hP hG₀ hP₀
      (fun y hy => hPG y hy.1) (fun z hz => hGP z hz.1) hflat A hA hlam
      (fun z hz => hell z hz.2) p' hp' f he' h0U₀ (by rwa [hG0])
  have hforward := chart_quasiMeasurePreserving volume hU₀ hV₀
    (hVb.subset inter_subset_left) hG.continuous (hP.of_le (by simp))
    hG₀ hP₀ (fun y hy => hPG y hy.1) (fun z hz => hGP z hz.1)
  have hcut := (ae_restrict_iff' hU₀.measurableSet).mp (hforward.ae hp'eq)
  refine ⟨k, U₀, V₀, G, P, O, q, hU₀, hV₀,
    hUb.subset inter_subset_left, hVb.subset inter_subset_left,
    h0U₀, hxV₀, inter_subset_right, hG, hP, hG0, hPx, hG₀, hP₀,
    (fun y hy => hPG y hy.1), (fun z hz => hGP z hz.1), ?_,
    hO, h0O, hOU₀, hq, ?_, hder⟩
  · intro y hy
    simpa only [hrx, sub_zero] using hlevel y hy.1
  · filter_upwards [hqeq, hcut] with y hy hc
    intro hyO
    obtain ⟨hv, hd⟩ := hy hyO
    obtain ⟨hcv, hcd⟩ := hc (hOU₀ hyO) (hGO y hyO)
    exact ⟨hv.trans hcv, hd.trans (congrArg (chartGradientMap G y) hcd)⟩

end PDELib.Elliptic.Boundary
