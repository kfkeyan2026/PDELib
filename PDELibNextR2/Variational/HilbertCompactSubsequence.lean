module
public import PDELibNext.Variational.ReflexiveWeakCompactness
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Sequences

/-! Bounded Hilbert sequences admit a common weakly convergent subsequence
which converges strongly after any given compact linear map. No separability
assumption on the ambient space. 通过可数集合的弱闭包选取同一条子列。 -/
@[expose] public noncomputable section
open Set Filter Metric Bornology InnerProductSpace TopologicalSpace
open scoped Topology
namespace PDELib.Variational.HilbertCompactSubsequence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Riesz representation identifies a real Hilbert space with its bidual. -/
theorem hilbert_reflexive : Reflexive.IsReflexive H := by
  intro Φ
  let R : H →L[ℝ] StrongDual ℝ H := (toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
  let w := (toDual ℝ H).symm (Φ.comp R)
  refine ⟨w,?_⟩
  ext f
  change f w = Φ f
  let y := (toDual ℝ H).symm f
  have hy : R y = f := (toDual ℝ H).apply_symm_apply f
  have hw : (toDual ℝ H) w = Φ.comp R := (toDual ℝ H).apply_symm_apply _
  calc
    f w = inner ℝ y w := congrArg (fun A : StrongDual ℝ H => A w) hy.symm
    _ = inner ℝ w y := real_inner_comm _ _
    _ = Φ (R y) := congrArg (fun A : StrongDual ℝ H => A y) hw
    _ = Φ f := congrArg Φ hy

/-- Weak sequential compactness of a bounded sequence in any real Hilbert space. -/
theorem exists_weak (u : ℕ → H) {B : ℝ} (hu : ∀ n, ‖u n‖ ≤ B) :
    ∃ v : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ F : StrongDual ℝ H, Tendsto (fun n => F (u (φ n))) atTop (𝓝 (F v)) := by
  let S := range u
  let K := closure (toWeakSpace ℝ H '' S)
  have hs : IsBounded S := (isBounded_closedBall (x := (0:H)) (r := B)).subset (by
    rintro x ⟨n,rfl⟩; simpa using hu n)
  obtain ⟨hK,hm⟩ := Reflexive.countable_weakClosure hilbert_reflexive hs (countable_range u)
  let : MetrizableSpace K := hm
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let x (n : ℕ) : K := ⟨toWeakSpace ℝ H (u n),subset_closure (mem_image_of_mem _ (mem_range_self n))⟩
  obtain ⟨z,_,φ,hφ,hl⟩ := isCompact_univ.tendsto_subseq (x := x) (fun n => mem_univ _)
  refine ⟨(toWeakSpace ℝ H).symm z.val,φ,hφ,fun F => ?_⟩
  have he := (WeakBilin.eval_continuous (topDualPairing ℝ H).flip F).tendsto z.val
  exact he.comp (continuous_subtype_val.continuousAt.tendsto.comp hl)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Simultaneous weak convergence and strong convergence under a compact map,
with identification of both limits. -/
theorem exists_weak_and_strong_image (L : H →L[ℝ] Y) (hc : IsCompactOperator L)
    (u : ℕ → H) {B : ℝ} (hu : ∀ n, ‖u n‖ ≤ B) :
    ∃ v : H, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∀ F : StrongDual ℝ H, Tendsto (fun n => F (u (ψ n))) atTop (𝓝 (F v))) ∧
      Tendsto (fun n => L (u (ψ n))) atTop (𝓝 (L v)) := by
  obtain ⟨v,φ,hφ,hw⟩ := exists_weak u hu
  have hK := hc.isCompact_closure_image_closedBall B
  obtain ⟨y,_,σ,hσ,hs⟩ := hK.tendsto_subseq (x := fun n => L (u (φ n)))
    (fun n => subset_closure ⟨u (φ n),by simpa using hu (φ n),rfl⟩)
  have weak (F : StrongDual ℝ H) := (hw F).comp hσ.tendsto_atTop
  have eq (l : StrongDual ℝ Y) : l y = l (L v) :=
    tendsto_nhds_unique ((l.continuous.tendsto y).comp hs) (weak (l.comp L))
  obtain ⟨l,_,hl⟩ := exists_dual_vector'' ℝ (y-L v)
  change l (y-L v) = ‖y-L v‖ at hl
  have hzero : y = L v := sub_eq_zero.mp (norm_eq_zero.mp (by
    rw [← hl,map_sub,eq,sub_self]))
  exact ⟨v,φ ∘ σ,hφ.comp hσ,weak,hzero ▸ hs⟩

end PDELib.Variational.HilbertCompactSubsequence
