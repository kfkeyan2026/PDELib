module

/-
Adapted from OpenAI math. SPDX-License-Identifier: Apache-2.0
Source: lean/OAI/Analysis/PDE/Weak/Boundary/TangentialLocalH1.lean
Pinned commit: 4eaee87548250b2682affda7d05d947c05554bae
Import/visibility/namespace changes and any API repairs are recorded in provenance.
-/

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.TangentialH1Cutoff
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.TangentialLocalH2
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.SmoothGradient

@[expose] public section

/-! Tangential derivatives remain in the genuine zero-boundary H¹
completion.  This is the boundary input for differentiating the equation
and iterating higher regularity. -/

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace PDELib.External.OpenAI.Analysis.PDE.Weak

open PDELib.External.OpenAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem local_halfspace_tangential_H1_derivative
    (ℓ : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ)
    (A : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam Λ D K L : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < ℓ x})
    (f : Lp ℝ 2 (volume : Measure (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)))
     {U : Set (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hweak : WeakDivergenceEquation ({x | 0 < ℓ x} ∩ U)
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (hsub : tsupport η ⊆ U)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖PDELib.External.OpenAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (hηL : ∀ x, ‖fderiv ℝ η x‖ ≤ L)
    (j : Fin (m + 1)) (htangent : ℓ (Pi.single j 1) = 0) :
    ∃ q : H1Pair m, q ∈ H1Zero {x | 0 < ℓ x} ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by simp)) hηM hηK p).1 q.1 ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by simp)) hηM hηK p).2 q.2 := by
  let : CompleteSpace (PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m) := FiniteDimensional.completeSpace ℝ (PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m)
  let : CompleteSpace (PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m) :=
    FiniteDimensional.completeSpace ℝ (PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m)
  let v : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single j 1
  have hv : ‖v‖ = 1 := by simp [v, Pi.norm_single]
  obtain ⟨s, hs0, hsn, hshift⟩ :=
    exists_small_backward_shifts hs.isCompact hU hsub v hv.le
  obtain ⟨J, _, hJ⟩ := exists_cellGradient_derivative_bound hη hs
  have hg : ContDiff ℝ 1 (PDELib.External.OpenAI.Analysis.PDE.Variational.cellGradient η) := (contDiff_cellGradient hη).of_le (by simp)
  let E := ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
    4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam
  have hE : 0 ≤ E := by dsimp [E]; positivity
  apply exists_H1_tangential_derivative_cutoff ℓ p hp η hη hs
    hηM hηK j htangent hs0 hsn (L := L) (J := J) (C := Real.sqrt E)
  · intro n x
    simpa only [hv, mul_one, Real.norm_eq_abs] using
      norm_differenceQuotient_le η (hη.of_le (by simp)) v x (hsn n) (fun t _ => hηL _)
  · intro n x
    simpa only [hv, mul_one] using
      norm_differenceQuotient_le (PDELib.External.OpenAI.Analysis.PDE.Variational.cellGradient η) hg v x (hsn n) (fun t _ => hJ _)
  · intro n
    have hAD : ∀ x, ‖differenceQuotient v (s n) A x‖ ≤ D := by
      intro x
      simpa only [hv, mul_one] using norm_differenceQuotient_le A hA v x (hsn n)
        (fun t _ => hDA _)
    have henergy := local_halfspace_tangential_difference_energy ℓ A hA.continuous hlam hΛ hD hK hAM hell
      p hp f hweak η hη hηM hηK j htangent (hsn n) hAD hsub (hshift n)
    change ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume v (s n) p.2)‖ ^ 2 ≤ E at henergy
    nlinarith [Real.sq_sqrt hE, Real.sqrt_nonneg E,
      norm_nonneg (cutoffL2 η hη.continuous hηM (differenceQuotientL2 volume v (s n) p.2))]

end PDELib.External.OpenAI.Analysis.PDE.Weak
