module

/-
Adapted from OpenAI math (Apache-2.0), pinned commit
4eaee87548250b2682affda7d05d947c05554bae.
Source: lean/OAI/Analysis/PDE/Weak/Boundary/Halfspace/Neighborhood.lean,
the H² conclusion and its cutoff construction from halfspace_H2_near_point.
The additional tangential H¹ conclusion is not part of this wrapper.
SPDX-License-Identifier: Apache-2.0
-/

public import PDELib.External.OpenAI.Analysis.PDE.Weak.Boundary.Halfspace.H2

/-!
# Local H² regularity of a zero-Dirichlet weak solution at a flat boundary

The zero-Dirichlet hypothesis is the actual closure of compactly supported smooth
function/gradient pairs in the global L² × L² graph space, with support in the
open coordinate halfspace. The weak divergence equation is tested against
compactly supported smooth functions. No second derivative of the solution is
assumed.

The conclusion constructs L² weak derivatives of its L² gradient on a genuine
neighborhood intersected with the halfspace. The point may lie on the boundary.
Coefficients are globally smooth, uniformly elliptic, bounded, and have bounded
first derivative; the source is L². This is a local boundary theorem, not a
global bounded-domain H² estimate or a curved-boundary theorem with merely L²
source.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Topology
open PDELib.External.OpenAI.Analysis.PDE.Variational
open PDELib.External.OpenAI.Analysis.PDE.Weak

namespace PDELib.Elliptic.Boundary

variable {m : ℕ}

/-- A zero-Dirichlet H¹ weak solution with L² source has an L² weak Hessian
near every point, including points of the flat boundary. All cutoff data are
constructed in the proof. -/
theorem halfspace_weak_h2_near_point
    (k : Fin (m + 1)) (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam Λ D : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (CellCoordinates m)))
    (hweak : WeakDivergenceEquation {x | 0 < x k}
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (x₀ : CellCoordinates m) :
    ∃ V : Set (CellCoordinates m), IsOpen V ∧ x₀ ∈ V ∧
      (∀ j : Fin (m + 1), ∃ g : Lp (CellVectors m) 2 (volume : Measure (CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume ({x | 0 < x k} ∩ V) (Pi.single j 1) p.2 g) := by
  obtain ⟨η, hη, hηrange, hone, hzero⟩ := PDELib.External.OpenAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact
    (isCompact_closedBall x₀ 1) (isOpen_ball : IsOpen (ball x₀ 2))
    (closedBall_subset_ball (by norm_num)) (k := ⊤)
  have hηsupp : tsupport η ⊆ ball x₀ 2 := by
    intro x hx
    by_contra hnot
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hzero x hnot)) hx
  have hs : HasCompactSupport η :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport η) (isBounded_ball.subset hηsupp)
  have hηM : ∀ x, |η x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hηrange x).1]
    exact (hηrange x).2
  have hηone : ∀ x ∈ ball x₀ 1, η x = 1 := fun x hx =>
    (hone x (ball_subset_closedBall hx)).eq_of_nhds
  obtain ⟨K, hK⟩ := (hasCompactSupport_cellGradient hs).exists_bound_of_continuous
    (continuous_cellGradient (hη.of_le (by simp)))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨L, hL⟩ := (hs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((hη.of_le (by simp) : ContDiff ℝ 1 η).continuous_fderiv one_ne_zero)
  refine ⟨ball x₀ 1, isOpen_ball, mem_ball_self (by norm_num), ?_⟩
  exact halfspace_gradient_weak_derivatives_on_plateau k A hA hlam hΛ hD hK0 hAM hDA hell
    p hp f hweak η hη hs hηM hK hL isOpen_ball hηone

set_option backward.isDefEq.respectTransparency false in
/-- In particular, a zero-Dirichlet weak solution of `-Δu = f` with L² source
has local L² second weak derivatives up to the coordinate boundary. -/
theorem halfspace_poisson_weak_h2_near_point
    (k : Fin (m + 1)) (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (CellCoordinates m)))
    (hweak : WeakDivergenceEquation {x | 0 < x k} p.2 f)
    (x₀ : CellCoordinates m) :
    ∃ V : Set (CellCoordinates m), IsOpen V ∧ x₀ ∈ V ∧
      (∀ j : Fin (m + 1), ∃ g : Lp (CellVectors m) 2 (volume : Measure (CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume ({x | 0 < x k} ∩ V) (Pi.single j 1) p.2 g) := by
  let A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m :=
    fun _ => ContinuousLinearMap.id ℝ (CellVectors m)
  have hA : ContDiff ℝ ∞ A := contDiff_const
  have hAM : ∀ x, ‖A x‖ ≤ (1 : ℝ) := fun _ => ContinuousLinearMap.norm_id_le
  have hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ (0 : ℝ) := by
    intro x
    simp only [A, fderiv_const_apply]
    exact (norm_zero (E := CellCoordinates m →L[ℝ]
      (CellVectors m →L[ℝ] CellVectors m))).le
  have hell : ∀ x z, (1 : ℝ) * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z := by
    intro x z
    simp [A]
  have hweakA : WeakDivergenceEquation {x | 0 < x k}
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable
        (Eventually.of_forall hAM) p.2) f := by
    apply hweak.congr_ae ?_ EventuallyEq.rfl
    simpa only [A, ContinuousLinearMap.id_apply] using
      (fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
        (Eventually.of_forall hAM) p.2).symm
  exact halfspace_weak_h2_near_point k A hA (by norm_num) (by norm_num)
    (by norm_num) hAM hDA hell p hp f hweakA x₀

end PDELib.Elliptic.Boundary

