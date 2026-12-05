module

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.Chart.Equation
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.Chart.LocalEllipticity
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.Halfspace.LocalNeighborhood
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.CoefficientExtension
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.CutoffExistence

/-!
# L2-forcing regularity in a genuine smooth boundary chart

The chart and H1 pullback used here are actual smooth coordinate maps and actual
L2 function-gradient pairs. The output consists of L2 weak derivatives of the
pulled-back gradient; no H2 regularity is assumed. This is a coordinate H2
statement, not yet the Cartesian second-derivative pullback theorem.

The assembly adapts the chart argument and coefficient localization from
OpenAI/math at 4eaee87548250b2682affda7d05d947c05554bae, Apache-2.0.
The forcing is only in L2; the smooth-forcing classical bootstrap is not used.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak

namespace PDELib.Elliptic.Boundary

variable {m : ℕ}

/-- Local ellipticity suffices for L2-forcing halfspace H2 regularity;
global coefficient and derivative bounds are constructed by cutoff. -/
theorem local_halfspace_H2_of_local_ellipticity
    (k : Fin (m + 1))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {U : Set (CellCoordinates m)} (hU : IsOpen U)
    (hell : ∀ x ∈ U, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (CellCoordinates m)))
    (he : WeakDivergenceEquation ({x | 0 < x k} ∩ U) (fun x => A x (p.2 x)) f)
    {x₀ : CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ V : Set (CellCoordinates m), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ∀ j : Fin (m + 1), ∃ g : Lp (CellVectors m) 2 (volume : Measure (CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume ({x | 0 < x k} ∩ V)
          (Pi.single j 1) p.2 g := by
  obtain ⟨θ, U₀, hU₀, hxU₀, hU₀U, hθ, hθs, hθsub, hθrange, hθone⟩ :=
    exists_cutoff_with_open_plateau hU hx₀
  let B := ellipticExtension A θ lam
  have hB : ContDiff ℝ ∞ B :=
    (hθ.smul hA).add ((contDiff_const.sub hθ).smul contDiff_const)
  have hBe : ∀ y z, lam * ‖z‖ ^ 2 ≤ inner ℝ (B y z) z :=
    ellipticExtension_elliptic hθrange hθsub hell
  obtain ⟨M, D, hM, hD, hBM, hBD⟩ :=
    ellipticExtension_bounded_C1 (hA.of_le (by simp)) (hθ.of_le (by simp)) hθs lam
  have heB : WeakDivergenceEquation ({x | 0 < x k} ∩ U₀) (fun y => B y (p.2 y)) f := by
    apply weakEquation_congr_on he (inter_subset_inter_right _ hU₀U)
    · exact Eventually.of_forall (fun y hy => by
        rw [show B y = A y from ellipticExtension_eq lam (hθone y hy.2)])
    · exact Eventually.of_forall (fun _ _ => rfl)
  have heBm := heB.congr_ae
    (fieldMultiplierCLM_ae B hB.continuous.aestronglyMeasurable
      (Eventually.of_forall hBM) p.2).symm Filter.EventuallyEq.rfl
  obtain ⟨V, hV, hxV, hVU₀, hder, _⟩ := local_halfspace_H2_near_point
    k B hB hlam hM hD hBM hBD hBe p hp f hU₀ heBm x₀ hxU₀
  exact ⟨V, hV, hxV, hVU₀.trans hU₀U, hder⟩

/-- In a genuine smooth flattening chart, an L2-forcing weak solution has
an actual H1 pullback whose gradient has all coordinate weak derivatives in L2. -/
theorem chart_weak_solution_coordinateH2
    (k : Fin (m + 1)) {U V Ω W : Set (CellCoordinates m)}
    (hU : IsOpen U) (hV : IsOpen V) (hΩ : IsOpen Ω) (hW : IsOpen W)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    {G P : CellCoordinates m → CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ z ∈ V, G (P z) = z)
    (hflat : ∀ y ∈ U, G y ∈ Ω ↔ 0 < y k)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ z ∈ V, ∀ v, lam * ‖v‖^2 ≤ inner ℝ (A z v) v)
    (p : H1Pair m) (hp : p ∈ H1Zero (V ∩ Ω))
    (f : Lp ℝ 2 (volume : Measure (CellCoordinates m)))
    (he : WeakDivergenceEquation (W ∩ Ω) (fun z => A z (p.2 z)) f)
    {x : CellCoordinates m} (hx : x ∈ U) (hxW : G x ∈ W) :
    ∃ (O : Set (CellCoordinates m)) (q : H1Pair m),
      IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ (∀ y ∈ O, G y ∈ W) ∧
      q ∈ H1Zero {y | 0 < y k} ∧
      (∀ᵐ y ∂volume, y ∈ O → q.1 y = p.1 (G y) ∧
        q.2 y = chartGradientMap G y (p.2 (G y))) ∧
      (∀ j : Fin (m + 1), ∃ d : Lp (CellVectors m) 2 (volume : Measure (CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume ({y | 0 < y k} ∩ O)
          (Pi.single j 1) q.2 d) := by
  obtain ⟨T, hTv, hTg, hT0⟩ := exists_chartH1Pullback hU hV hUb hVb hG hP hGU hPV hPG hGP
  let p' := T p
  have hp' : p' ∈ H1Zero {y | 0 < y k} := by
    have hpt := hT0 (V ∩ Ω) inter_subset_left p hp
    apply closure_mono (s := smoothH1Graph (U ∩ G ⁻¹' (V ∩ Ω)))
      (t := smoothH1Graph {y | 0 < y k}) _ hpt
    rintro a ⟨v, hv, hvs, hvsub, rfl⟩
    refine ⟨v, hv, hvs, ?_, rfl⟩
    intro y hy
    have hh := hvsub hy
    exact (hflat y hh.1).mp hh.2.2
  have hgrad : ∀ᵐ y ∂volume, y ∈ U → p'.2 y = chartGradientMap G y (p.2 (G y)) := by
    filter_upwards [hTg p] with y hy
    intro hyU
    simpa only [indicator_of_mem hyU] using hy
  obtain ⟨Ue, w, lam', hUe, hxUe, hUeU, hw, hlam', hwe, hBe⟩ :=
    exists_chart_local_ellipticity hU hG hP hGU hPG A hlam hell hx
  let U₀ := Ue ∩ G ⁻¹' W
  let V₀ := V ∩ P ⁻¹' U₀
  have hU₀ : IsOpen U₀ := hUe.inter (hW.preimage hG.continuous)
  have hV₀ : IsOpen V₀ := hV.inter (hU₀.preimage hP.continuous)
  have hU₀U : U₀ ⊆ U := inter_subset_left.trans hUeU
  have hx₀ : x ∈ U₀ := ⟨hxUe, hxW⟩
  have hG₀ : MapsTo G U₀ V₀ := by
    intro y hy
    exact ⟨hGU (hU₀U hy), by simpa only [mem_preimage, hPG y (hU₀U hy)] using hy⟩
  have hP₀ : MapsTo P V₀ U₀ := fun _ hz => hz.2
  have hV₀W : V₀ ⊆ W := by
    intro z hz
    have hh : G (P z) ∈ W := hz.2.2
    simpa only [hGP z hz.1] using hh
  have he₀ : WeakDivergenceEquation (V₀ ∩ Ω) (fun z => A z (p.2 z)) f := by
    intro φ hφ hs hsub
    exact he φ hφ hs (hsub.trans (fun z hz => ⟨hV₀W hz.1, hz.2⟩))
  have htrans := chart_weakDivergenceEquation hU₀ hV₀ hΩ
    (hVb.subset inter_subset_left) hG hP hG₀ hP₀
    (fun y hy => hPG y (hU₀U hy)) (fun z hz => hGP z hz.1) A p p' f w
    (fun y hy => hwe y hy.1)
    (hgrad.mono (fun y hy hz => hy (hU₀U hz))) he₀
  have hdom : U₀ ∩ G ⁻¹' Ω = {y | 0 < y k} ∩ U₀ := by
    ext y
    exact ⟨fun hy => ⟨(hflat y (hU₀U hy.1)).mp hy.2, hy.1⟩,
      fun hy => ⟨hy.2, (hflat y (hU₀U hy.2)).mpr hy.1⟩⟩
  rw [hdom] at htrans
  obtain ⟨θ, U₁, hU₁, hxU₁, hU₁₀, hθ, hθs, _, _, hθone⟩ :=
    exists_cutoff_with_open_plateau hU₀ hx₀
  let a : CellCoordinates m → ℝ := fun y => θ y * w y
  have hac : Continuous a := (hθ.mul hw).continuous
  have has : HasCompactSupport a := hθs.mul_right
  obtain ⟨M, hM⟩ := has.exists_bound_of_continuous hac
  have haM : ∀ y, |a y| ≤ M := fun y => by simpa only [Real.norm_eq_abs] using hM y
  let pf : H1Pair m := ⟨f, 0⟩
  let f' : Lp ℝ 2 (volume : Measure (CellCoordinates m)) := cutoffL2 a hac haM (T pf).1
  have hff : ∀ᵐ y ∂volume, y ∈ {y | 0 < y k} ∩ U₁ → f' y = w y * f (G y) := by
    filter_upwards [cutoffL2_ae a hac haM (T pf).1, hTv pf] with y hy ht
    intro hyU
    rw [hy, ht, indicator_of_mem (hU₀U (hU₁₀ hyU.2))]
    change (θ y * w y) • f (G y) = w y * f (G y)
    rw [hθone y hyU.2, one_mul, smul_eq_mul]
  have he' : WeakDivergenceEquation ({y | 0 < y k} ∩ U₁)
      (fun y => chartCoefficient A G P w y (p'.2 y)) f' := by
    apply weakEquation_congr_on htrans (inter_subset_inter_right _ hU₁₀)
    · exact Eventually.of_forall (fun _ _ => rfl)
    · exact hff
  obtain ⟨O, hO, hxO, hO₁, hder⟩ :=
    local_halfspace_H2_of_local_ellipticity k (chartCoefficient A G P w)
      (contDiff_chartCoefficient hA hG hP hw) hlam' hU₁
      (fun y hy => hBe y (hU₁₀ hy).1) p' hp' f' he' hxU₁
  have hOU : O ⊆ U := hO₁.trans (hU₁₀.trans hU₀U)
  refine ⟨O, p', hO, hxO, hOU, (fun y hy => (hU₁₀ (hO₁ hy)).2), hp', ?_, hder⟩
  filter_upwards [hTv p, hgrad] with y hy hg
  intro hyO
  refine ⟨?_, hg (hOU hyO)⟩
  simpa only [indicator_of_mem (hOU hyO)] using hy

end PDELib.Elliptic.Boundary
