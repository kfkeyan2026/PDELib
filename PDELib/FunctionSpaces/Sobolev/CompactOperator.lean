module

public import PDELib.FunctionSpaces.Sobolev.CompactEmbedding
public import PDELib.FunctionSpaces.Sobolev.ZeroTrace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! The actual compact inclusion `H¹₀(Ω) → L²(Ω)` on a bounded open domain.
Newly authored assembly of the closed weak-derivative graph and the DG Rellich
proof in `CompactEmbedding`. No compactness or extension-domain hypothesis is
assumed. The Sobolev norm is the equivalent maximum graph norm.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PDELib.FunctionSpaces.Sobolev

/- The following total-boundedness argument adapts Mathlib's
`IsSeqCompact.totallyBounded`, Topology/Sequences.lean, at the pinned Mathlib
revision 1d2d28f3e26701df896ceae6d5f96e5fb8be4519.
Copyright (c) 2018 Jan-David Salchow. All rights reserved.
Authors: Jan-David Salchow, Patrick Massot, Yury Kudryashov.
Released under Apache-2.0; see licenses/Mathlib-LICENSE. -/
private theorem totallyBounded_of_subsequences {X : Type*} [UniformSpace X] {s : Set X}
    (h : ∀ u : ℕ → X, (∀ n, u n ∈ s) →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ v : X, Tendsto (u ∘ φ) atTop (𝓝 v)) :
    TotallyBounded s := by
  intro V V_in
  by_contra hn
  obtain ⟨u, u_in, hu⟩ :
      ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧
        ∀ n m, m < n → u n ∉ SetRel.ball V (u m) := by
    simp only [not_exists, not_and, not_subset, mem_iUnion₂, exists_prop] at hn
    simpa only [forall_and, forall_mem_image, not_and] using! seq_of_forall_finite_exists hn
  obtain ⟨φ, hφ, v, hv⟩ := h u u_in
  obtain ⟨N, hN⟩ : ∃ N, ∀ p q, p ≥ N → q ≥ N → (u (φ p), u (φ q)) ∈ V :=
    hv.cauchySeq.mem_entourage V_in
  exact hu (φ (N + 1)) (φ N) (hφ (Nat.lt_add_one N))
    (hN (N + 1) N N.le_succ le_rfl)

private theorem isCompact_closure_of_subsequences {X : Type*}
    [UniformSpace X] [CompleteSpace X] {s : Set X}
    (h : ∀ u : ℕ → X, (∀ n, u n ∈ s) →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ v : X, Tendsto (u ∘ φ) atTop (𝓝 v)) :
    IsCompact (closure s) :=
  (totallyBounded_of_subsequences h).closure.isCompact_of_isClosed isClosed_closure

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Every bounded sequence in the actual `H¹₀` quotient space has a subsequence
whose function classes converge in the actual `L²` norm. -/
theorem H10.tendsto_subseq_toL2 {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (u : ℕ → H10 hΩ) {R : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : DomainL2 Ω,
      Tendsto (fun n => H10.toL2 hΩ (u (φ n))) atTop (𝓝 v) := by
  have hR : 0 ≤ R := (norm_nonneg (u 0)).trans (hu 0)
  have hscale : R ≤ ((d : ℝ) + 1) * R := by
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith
  have hfun : ∀ n, eLpNorm (H10.toL2 hΩ (u n)) 2 (volume.restrict Ω) ≤
      ENNReal.ofReal (((d : ℝ) + 1) * R) := by
    intro n
    rw [← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      (((H10.norm_toL2_le hΩ (u n)).trans (hu n)).trans hscale)
  have hgrad : ∀ n, ∑ i : Fin d,
      eLpNorm (fun x => (H1.toWitness (H10.toH1 hΩ (u n))).weakGrad x i)
        2 (volume.restrict Ω) ≤ ENNReal.ofReal (((d : ℝ) + 1) * R) := by
    intro n
    change ∑ i : Fin d, eLpNorm (H1.partialL2 i (H10.toH1 hΩ (u n)))
      2 (volume.restrict Ω) ≤ _
    simp_rw [← Lp.eNorm_def, ← ofReal_norm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      ∑ i : Fin d, ‖H1.partialL2 i (H10.toH1 hΩ (u n))‖ ≤ ∑ _i : Fin d, R :=
        Finset.sum_le_sum fun i _ => (H10.norm_partialL2_le hΩ (u n) i).trans (hu n)
      _ = (d : ℝ) * R := by simp
      _ ≤ ((d : ℝ) + 1) * R := by nlinarith
  obtain ⟨φ, hφ, v, hv, hlim⟩ := Compact.rellich_H01_seq hΩ hΩ_bdd
    (fun n => H10.memH01 hΩ (u n))
    (fun n => H1.toWitness (H10.toH1 hΩ (u n))) hfun hgrad
  exact ⟨φ, hφ, hv.toLp v, Lp.tendsto_Lp_of_tendsto_eLpNorm v hv hlim⟩

/-- The image of each closed Sobolev ball is relatively compact in `L²`. -/
theorem H10.isCompact_closure_image_closedBall {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (R : ℝ) :
    IsCompact (closure (H10.toL2 hΩ '' Metric.closedBall (0 : H10 hΩ) R)) := by
  apply isCompact_closure_of_subsequences
  intro v hv
  have hv' : ∀ n, ∃ w : H10 hΩ,
      w ∈ Metric.closedBall (0 : H10 hΩ) R ∧ H10.toL2 hΩ w = v n := hv
  choose u hu heq using hv'
  have hbound : ∀ n, ‖u n‖ ≤ ‖(0 : H10 hΩ)‖ + R := by
    intro n
    exact norm_le_of_mem_closedBall (b := u n) (a := (0 : H10 hΩ)) (r := R) (hu n)
  obtain ⟨φ, hφ, v_lim, hlim⟩ := H10.tendsto_subseq_toL2 hΩ hΩ_bdd u hbound
  refine ⟨φ, hφ, v_lim, ?_⟩
  simpa only [Function.comp_def, heq] using hlim

/-- **Rellich compact embedding:** the canonical map from the actual complete
zero-trace Sobolev space into `L²(Ω)` is a compact continuous linear operator.
Only openness and boundedness of the domain are required. -/
theorem H10.isCompactOperator_toL2 {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) : IsCompactOperator (H10.toL2 hΩ) := by
  refine ⟨closure (H10.toL2 hΩ '' Metric.closedBall (0 : H10 hΩ) 1),
    H10.isCompact_closure_image_closedBall hΩ hΩ_bdd 1, ?_⟩
  refine Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : H10 hΩ) zero_lt_one) ?_
  intro u hu
  exact subset_closure ⟨u, hu, rfl⟩

end PDELib.FunctionSpaces.Sobolev
