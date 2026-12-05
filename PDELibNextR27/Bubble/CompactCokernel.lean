import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Cokernels of compact perturbations of the identity

Original private PDELib R27 proofs by OpenAI Codex /resonant_cokernel_r27.
We reuse Mathlib's quotient topology and compact-identity finite-dimensional
criterion (Anatole Dedecker, Sharvil Kesarwani, Bhavik Mehta, Thomas Browning;
Apache-2.0, notices retained in the pinned dependency). The quotient projection
itself is compact because it agrees with its composition with the actual compact
operator. Its openness then makes the quotient locally compact. Closedness of
the range is required only to make that quotient Hausdorff; it is proved
separately for the actual Jacobi operator. Private research use only.
-/
noncomputable section
open Set Filter Topology
namespace PDELibNextR27.CompactCokernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quotient projection agrees with its composition with the compact term. -/
theorem quotient_comp_eq (K : E →L[ℝ] E) :
    ((1 - K).range.mkQL : E →L[ℝ] E ⧸ (1 - K).range) ∘ K =
      ((1 - K).range.mkQL : E →L[ℝ] E ⧸ (1 - K).range) := by
  funext x
  have h : ((1 - K).range.mkQ) (x - K x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  change (1 - K).range.mkQ (K x) = (1 - K).range.mkQ x
  rw [map_sub] at h
  exact (sub_eq_zero.mp h).symm

/-- Compactness passes to the genuine quotient projection, without choosing a section. -/
theorem quotient_compact (K : E →L[ℝ] E) (hK : IsCompactOperator K) :
    IsCompactOperator ((1 - K).range.mkQL : E →L[ℝ] E ⧸ (1 - K).range) := by
  have h := hK.clm_comp (1 - K).range.mkQL
  rwa [quotient_comp_eq] at h

/-- A closed-range compact perturbation has a finite-dimensional actual cokernel.
No inverse, finite-codimension assumption, or complement is supplied. -/
theorem finiteDimensional_cokernel (K : E →L[ℝ] E) (hK : IsCompactOperator K)
    (hr : IsClosed ((1 - K).range : Set E)) :
    FiniteDimensional ℝ (E ⧸ (1 - K).range) := by
  let R := (1 - K).range
  let : IsClosed (R : Set E) := hr
  obtain ⟨A,hA,hpre⟩ := quotient_compact K hK
  have hmap : Filter.map R.mkQ (𝓝 (0 : E)) = 𝓝 (0 : E ⧸ R) := by
    have h := R.isOpenMap_mkQ.map_nhds_eq (R.continuous_mkQ.continuousAt (x := 0))
    rw [map_zero] at h
    exact h
  have hA0 : A ∈ 𝓝 (0 : E ⧸ R) := by
    rw [← hmap]
    exact hpre
  exact FiniteDimensional.of_isCompactOperator_id ⟨A,hA,hA0⟩

end PDELibNextR27.CompactCokernel
