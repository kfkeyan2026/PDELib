import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Bounded-functional compatibility for an actual closed range

Original private PDELib R27 proofs by OpenAI Codex /resonant_cokernel_r27.
We reuse Mathlib's real Hahn--Banach separation and the continuous quotient map
(Sebastien Gouezel, Filippo A. E. Nuccio, Anatole Dedecker, Sharvil Kesarwani;
Apache-2.0 notices retained). The quotient-separation approach also occurs in
frenzymath/HolomorphicAnosov, Analysis/Normed/RudinAnnihilatorClosure.lean
(blob 1a59325697b1a24f47c125c1b1f7736a3984bd9f); that reference was identified
in the upstream audit. No source text from that repository is copied here.
The annihilators are bounded functionals, not an unproved integral pairing
with physical homogeneous solutions. Private research use only.
-/
noncomputable section
open Set
namespace PDELibNextR27.ClosedRangeCompatibility

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every vector outside a closed subspace is detected by a bounded annihilator. -/
theorem exists_annihilator (S : Submodule ℝ F) (hS : IsClosed (S : Set F))
    {y : F} (hy : y ∉ S) :
    ∃ ℓ : F →L[ℝ] ℝ, (∀ z ∈ S, ℓ z = 0) ∧ ℓ y ≠ 0 := by
  let : IsClosed (S : Set F) := hS
  have hq : S.mkQ y ≠ 0 := fun h => hy ((Submodule.Quotient.mk_eq_zero _).mp h)
  obtain ⟨ℓ,hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hq
  refine ⟨ℓ.comp S.mkQL,?_,hℓ⟩
  intro z hz
  change ℓ (S.mkQ z) = 0
  have hz0 : S.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hz
  rw [hz0,map_zero]

/-- Solvability is equivalent to all bounded annihilator compatibility conditions. -/
theorem mem_range_iff (T : E →L[ℝ] F) (hT : IsClosed (T.range : Set F)) (y : F) :
    y ∈ T.range ↔ ∀ ℓ : F →L[ℝ] ℝ, (∀ x, ℓ (T x) = 0) → ℓ y = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ ℓ hℓ
    exact hℓ x
  · intro h
    by_contra hy
    obtain ⟨ℓ,hℓ,hne⟩ := exists_annihilator T.range hT hy
    exact hne (h ℓ (fun x => hℓ _ (T.mem_range_self x)))

/-- Failure of compatibility supplies a genuine bounded obstruction, not merely
an empty algebraic range membership proposition. -/
theorem not_mem_range_iff (T : E →L[ℝ] F) (hT : IsClosed (T.range : Set F)) (y : F) :
    y ∉ T.range ↔ ∃ ℓ : F →L[ℝ] ℝ, (∀ x, ℓ (T x) = 0) ∧ ℓ y ≠ 0 := by
  constructor
  · intro hy
    obtain ⟨ℓ,hℓ,hne⟩ := exists_annihilator T.range hT hy
    exact ⟨ℓ,fun x => hℓ _ (T.mem_range_self x),hne⟩
  · rintro ⟨ℓ,hℓ,hne⟩ hy
    exact hne ((mem_range_iff T hT y).mp hy ℓ hℓ)

end PDELibNextR27.ClosedRangeCompatibility
