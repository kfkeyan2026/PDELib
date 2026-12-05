module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Tactic

/-! # 自反空间中的弱紧性 / Weak compactness in reflexive spaces
The reflexivity input is exactly surjectivity of the canonical map into the
continuous bidual. A bounded countable set has a compact metrizable weak closure
even when the ambient space and its dual are nonseparable. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace Filter Metric Bornology
namespace PDELib.Variational.Reflexive
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reflexivity expressed entirely in the usual continuous double dual. -/
def IsReflexive (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)

/-- Bounded sets have compact weak closure, by the canonical bidual embedding. -/
theorem compact_weakClosure (hE : IsReflexive E) {S : Set E} (hb : IsBounded S) :
    IsCompact (closure (toWeakSpace ℝ E '' S)) := by
  apply NormedSpace.isCompact_closure_of_isBounded
  · simpa only [Set.preimage_image_eq _ (toWeakSpace ℝ E).injective] using hb
  · intro w _
    obtain ⟨x, hx⟩ := hE w.toStrongDual
    refine ⟨toWeakSpace ℝ E x, ?_⟩
    change StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ E x) = w
    exact congrArg StrongDual.toWeakDual hx

/-- A countable collection of norm-one-bounded tests separates every vector in
a separable linear subspace, using ambient Hahn–Banach norming functionals. -/
private theorem separating (V : Submodule ℝ E) [SeparableSpace V] :
    ∃ F : ℕ → StrongDual ℝ E, ∀ x ∈ V, (∀ n, F n x = 0) → x = 0 := by
  choose F hnorm heval using fun n : ℕ => exists_dual_vector'' ℝ ((denseSeq V n : V) : E)
  refine ⟨F, ?_⟩
  intro x hx hall
  by_contra hne
  have hxpos := norm_pos_iff.mpr hne
  obtain ⟨n, hn⟩ := (denseRange_denseSeq V).exists_dist_lt (⟨x,hx⟩ : V) (div_pos hxpos (by norm_num : (0:ℝ)<3))
  let y : E := denseSeq V n
  change dist x y < ‖x‖/3 at hn
  rw [dist_eq_norm] at hn
  have hn' : ‖y - x‖ < ‖x‖ / 3 := by rwa [norm_sub_rev]
  have hy : (F n) (y-x) = ‖y‖ := by rw [map_sub,hall,sub_zero]; exact heval n
  have hy' := (F n).le_of_opNorm_le (hnorm n) (y-x)
  rw [hy, Real.norm_of_nonneg (norm_nonneg _), one_mul] at hy'
  have h := norm_sub_norm_le x y
  linarith

/-- The weak closure of any bounded countable subset is compact and metrizable.
The ambient weak topology need not have a countable neighborhood basis. -/
theorem countable_weakClosure (hE : IsReflexive E) {S : Set E} (hb : IsBounded S)
    (hc : S.Countable) : IsCompact (closure (toWeakSpace ℝ E '' S)) ∧
    MetrizableSpace (closure (toWeakSpace ℝ E '' S)) := by
  let V := (Submodule.span ℝ S).topologicalClosure
  let K := closure (toWeakSpace ℝ E '' S)
  have hK : IsCompact K := compact_weakClosure hE hb
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hSep : IsSeparable (V : Set E) := hc.isSeparable.span.closure
  let : SeparableSpace V := hSep.separableSpace
  have hVs : S ⊆ V := Subset.trans (Submodule.subset_span (R := ℝ)) subset_closure
  have hcV : IsClosed (V : Set E) := (Submodule.span ℝ S).isClosed_topologicalClosure
  have hV : IsClosed (toWeakSpace ℝ E '' (V : Set E)) := by
    rw [← closure_eq_iff_isClosed, ← V.convex.toWeakSpace_closure ℝ, hcV.closure_eq]
  have hKV : K ⊆ toWeakSpace ℝ E '' (V : Set E) :=
    closure_minimal (image_mono hVs) hV
  obtain ⟨F,hF⟩ := separating V
  refine ⟨hK, Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating
    (fun n (k : K) => F n ((toWeakSpace ℝ E).symm k.val)) ?_ ?_⟩
  · intro n
    exact (WeakBilin.eval_continuous (topDualPairing ℝ E).flip (F n)).comp continuous_subtype_val
  · intro x y hxy
    by_contra! he
    obtain ⟨a,ha,hxa⟩ := hKV x.property
    obtain ⟨b,hb',hyb⟩ := hKV y.property
    have hab : a-b=0 := hF _ (V.sub_mem ha hb') (by
      intro n
      have h := he n
      rw [← hxa, ← hyb] at h
      rw [map_sub, sub_eq_zero]
      simpa only [LinearEquiv.symm_apply_apply] using h)
    exact hxy (Subtype.ext (hxa.symm.trans ((congrArg _ (sub_eq_zero.mp hab)).trans hyb)))

end PDELib.Variational.Reflexive
