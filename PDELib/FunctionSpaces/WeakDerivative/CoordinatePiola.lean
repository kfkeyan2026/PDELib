module

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.Weak.Coordinates
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.Classical.Divergence
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Piola identity from the actual weak change-of-variables formula

This module derives divergence-free transformed constant fluxes from the proved
change-of-variables theorem. The Jacobian density may be represented by a globally
C1 function that agrees with the absolute Jacobian on the chart. No zero-trace
condition, weak derivative of the input function, or Piola identity is assumed.

New proof assembly using the pinned Apache-2.0 OpenAI weak-coordinate and
weak-to-classical divergence interfaces recorded in inventory/sources.tsv.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak

namespace PDELib.FunctionSpaces.WeakDerivative

variable {m : ℕ}

/-- A constant vector field has zero weak divergence on every open test domain. -/
theorem weakFluxEquation_const (Ω : Set (CellCoordinates m)) (v : CellCoordinates m) :
    WeakFluxEquation volume Ω (fun _ => v) (fun _ => 0) := by
  have h := classicalDivergence_weak_equation
    (H := fun _ : CellCoordinates m => (WithLp.toLp 2 v : CellVectors m))
    (contDiff_const : ContDiff ℝ 1 (fun _ : CellCoordinates m =>
      (WithLp.toLp 2 v : CellVectors m))) Ω
  simp only [classicalDivergence, fderiv_const_apply,
    zero_apply, Finset.sum_const_zero, neg_zero] at h
  exact (weakDivergenceEquation_iff_weakFluxEquation Ω _ _).mp h

/-- The Jacobian-weighted inverse differential applied to a constant vector is
divergence free in a genuine smooth chart. The density `w` only has to agree with
the absolute Jacobian on `U`; its C1 extension avoids differentiating absolute
value at unrelated points outside the chart. -/
theorem piola_column_divergence_eq_zero
    {U V : Set (CellCoordinates m)} (hU : IsOpen U) (hV : IsOpen V)
    (hVb : Bornology.IsBounded V)
    {G P : CellCoordinates m → CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ x ∈ V, G (P x) = x)
    {w : CellCoordinates m → ℝ} (hw : ContDiff ℝ 1 w)
    (hJ : ∀ y ∈ U, w y = |(fderiv ℝ G y).det|)
    (v : CellCoordinates m) :
    ∀ y ∈ U, (∑ i : Fin (m + 1),
      fderiv ℝ (fun z => w z * (fderiv ℝ P (G z) v) i) y (Pi.single i 1)) = 0 := by
  have hpull := (weakFluxEquation_const V v).pullback volume
    hU hV hVb hG hP hGU hPV hPG hGP
  let H : CellCoordinates m → CellVectors m :=
    fun y => WithLp.toLp 2 (w y • fderiv ℝ P (G y) v)
  have hweak : WeakFluxEquation volume U (fun y => WithLp.ofLp (H y)) (fun _ => 0) := by
    intro φ hφ hs hsub
    have hp := hpull φ hφ hs hsub
    have he : (∫ y, fderiv ℝ φ y (WithLp.ofLp (H y))) =
        ∫ y, fderiv ℝ φ y (|(fderiv ℝ G y).det| • fderiv ℝ P (G y) v) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        by_cases hy : y ∈ U
        · simp only [H, hJ y hy]
        · change fderiv ℝ φ y _ = fderiv ℝ φ y _
          rw [fderiv_of_notMem_tsupport ℝ (fun ht => hy (hsub ht))]
          rfl
    rw [he]
    simpa only [mul_zero] using hp
  have hD : ContDiff ℝ 1 (fun y => fderiv ℝ P (G y) v) :=
    ((hP.fderiv_right (m := 1) (by simp)).comp
      (hG.of_le (by simp))).clm_apply contDiff_const
  have hH : ContDiff ℝ 1 H := by
    apply (contDiff_piLp 2).mpr
    intro i
    change ContDiff ℝ 1 (fun y => w y * (fderiv ℝ P (G y) v) i)
    exact hw.mul ((contDiff_apply ℝ (fun _ : Fin (m + 1) => ℝ) i).comp hD)
  have he := ((weakDivergenceEquation_iff_weakFluxEquation U H (fun _ => 0)).mpr hweak).classical_eq
    hU hH continuous_const
  intro y hy
  have hz := neg_eq_zero.mp (he y hy)
  exact hz

/-- A finite smooth frame whose weighted sum is constant has no derivative
correction when each frame field is divergence free. This is the algebraic
cancellation used to turn pulled-back flux equations into scalar weak derivatives. -/
theorem finite_frame_cancellation
    {ι : Type*} [Fintype ι]
    {U : Set (CellCoordinates m)} (hU : IsOpen U)
    (a : ι → CellCoordinates m → ℝ)
    (B : ι → CellCoordinates m → CellCoordinates m)
    (ha : ∀ i, Differentiable ℝ (a i))
    (hB : ∀ i j, Differentiable ℝ (fun z => B i z j))
    (v : CellCoordinates m)
    (hframe : ∀ z ∈ U, ∑ i, a i z • B i z = v)
    (hdiv : ∀ i z, z ∈ U →
      (∑ j : Fin (m + 1), fderiv ℝ (fun t => B i t j) z (Pi.single j 1)) = 0) :
    ∀ y ∈ U, (∑ i, fderiv ℝ (a i) y (B i y)) = 0 := by
  classical
  intro y hy
  have hcoord (j : Fin (m + 1)) :
      (∑ i, (a i y * fderiv ℝ (fun z => B i z j) y (Pi.single j 1) +
        B i y j * fderiv ℝ (a i) y (Pi.single j 1))) = 0 := by
    have he : (fun z => ∑ i, a i z * B i z j) =ᶠ[𝓝 y] fun _ => v j := by
      filter_upwards [hU.mem_nhds hy] with z hz
      have hh := congrFun (hframe z hz) j
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hh
    have hd := congrArg (fun L : CellCoordinates m →L[ℝ] ℝ => L (Pi.single j 1))
      (he.fderiv_eq (𝕜 := ℝ))
    rw [fderiv_fun_sum (u := Finset.univ)
      (A := fun i z => a i z * B i z j) (fun i _ => (ha i y).mul (hB i j y))] at hd
    simp only [sum_apply, fderiv_fun_mul (ha _ y) (hB _ j y),
      add_apply, smul_apply, smul_eq_mul,
      fderiv_const_apply, zero_apply] at hd
    exact hd
  have hexpand (i : ι) :
      (∑ j : Fin (m + 1), B i y j * fderiv ℝ (a i) y (Pi.single j 1)) =
        fderiv ℝ (a i) y (B i y) := by
    calc
      _ = ∑ j : Fin (m + 1), fderiv ℝ (a i) y (B i y j • Pi.single j 1) := by
        simp only [map_smul, smul_eq_mul]
      _ = fderiv ℝ (a i) y (∑ j : Fin (m + 1), B i y j • Pi.single j 1) :=
        (map_sum _ _ _).symm
      _ = fderiv ℝ (a i) y (B i y) := by
        congr 1
        ext j
        simp [Pi.single_apply]
  have hs := congrArg (fun f : Fin (m + 1) → ℝ => ∑ j, f j) (funext hcoord)
  simp only [Finset.sum_const_zero] at hs
  rw [Finset.sum_comm] at hs
  have hterm (i : ι) :
      (∑ j : Fin (m + 1),
        (a i y * fderiv ℝ (fun z => B i z j) y (Pi.single j 1) +
        B i y j * fderiv ℝ (a i) y (Pi.single j 1))) =
          fderiv ℝ (a i) y (B i y) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdiv i y hy, mul_zero, zero_add,
      hexpand]
  simpa only [hterm] using hs

end PDELib.FunctionSpaces.WeakDerivative
