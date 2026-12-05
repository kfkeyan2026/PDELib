module

/-
Adapted from OpenAI math. SPDX-License-Identifier: Apache-2.0
Source: lean/OAI/Analysis/PDE/Weak/Boundary/TangentialLocalEnergy.lean
Pinned commit: 4eaee87548250b2682affda7d05d947c05554bae
Import/visibility/namespace changes and any API repairs are recorded in provenance.
-/

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.InteriorEstimate
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.H1Translation

@[expose] public section

/-! The actual difference-quotient energy estimate through a flat
zero-Dirichlet boundary, in every tangential coordinate direction. -/

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace PDELib.External.OpenAI.Analysis.PDE.Weak

open PDELib.External.OpenAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem local_halfspace_tangential_difference_energy
    (ℓ : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ)
    (A : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] PDELib.External.OpenAI.Analysis.PDE.Variational.CellVectors m)
    (hA : Continuous A) {lam Λ D K : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD0 : 0 ≤ D) (hK0 : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < ℓ x})
    (f : Lp ℝ 2 (volume : Measure (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)))
    {U : Set (PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hweak : WeakDivergenceEquation ({x | 0 < ℓ x} ∩ U)
      (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : PDELib.External.OpenAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖PDELib.External.OpenAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (j : Fin (m + 1)) (htangent : ℓ (Pi.single j 1) = 0) {h : ℝ} (hh : h ≠ 0)
    (hDA : ∀ x, ‖differenceQuotient (Pi.single j 1) h A x‖ ≤ D)
    (hsub : tsupport η ⊆ U)
    (hshift : (fun x => x + (-h) • Pi.single j 1) ⁻¹' tsupport η ⊆ U) :
    ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume (Pi.single j 1) h p.2)‖ ^ 2 ≤
      ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
        4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam := by
  have hpall : p ∈ H1Zero univ := by
    apply closure_mono (s := smoothH1Graph {x | 0 < ℓ x}) (t := smoothH1Graph univ) _ hp
    rintro q ⟨u, hu, hs, hsu, hq⟩
    exact ⟨u, hu, hs, subset_univ _, hq⟩
  apply interior_difference_energy_of_admissible A hA hlam hΛ hD0 hK0 hAM hell
    p hpall f hweak η hη hηM hηK j hh hDA (Ωtest := {x | 0 < ℓ x} ∩ tsupport η)
  let q := cutoffH1Pair η (hη.of_le (by simp)) hηM hηK
    (cutoffH1Pair η (hη.of_le (by simp)) hηM hηK
      (differenceH1Pair (Pi.single j 1) h p))
  have hd : differenceH1Pair (Pi.single j 1) h p ∈ H1Zero {x | 0 < ℓ x} :=
    PDELib.External.OpenAI.Analysis.PDE.Weak.H1Zero.tangential_difference ℓ hp _ htangent h
  have hc := PDELib.External.OpenAI.Analysis.PDE.Weak.H1Zero.cutoff hd η hη hηM hηK
    (show tsupport η ∩ {x | 0 < ℓ x} ⊆ {x | 0 < ℓ x} ∩ tsupport η from
      fun _ hx => ⟨hx.2, hx.1⟩)
  have hq : q ∈ H1Zero ({x | 0 < ℓ x} ∩ tsupport η) :=
    PDELib.External.OpenAI.Analysis.PDE.Weak.H1Zero.cutoff hc η hη hηM hηK inter_subset_right
  refine ⟨hq, PDELib.External.OpenAI.Analysis.PDE.Weak.H1Zero.difference hq _ (-h) ?_ ?_⟩
  · exact fun x hx => ⟨hx.1, hsub hx.2⟩
  · intro x hx
    refine ⟨?_, hshift hx.2⟩
    change 0 < ℓ x
    have hpos : 0 < ℓ (x + (-h) • Pi.single j 1) := hx.1
    simpa only [map_add, map_smul, htangent, smul_zero, add_zero] using hpos

end PDELib.External.OpenAI.Analysis.PDE.Weak
