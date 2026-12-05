module

public import PDELib.Variational.BrowderMinty
public import PDELibNext.Variational.ReflexiveWeakCompactness
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-! # Browder–Minty in a real reflexive normed space

Finite-dimensional test spaces carry noncanonical Euclidean coordinates.
Compressing the dual pairing in those coordinates gives zeros of every Galerkin
problem. Their norms in the original space have a common bound. Weak-star
compactness in the bidual and reflexivity give a point satisfying every Minty
inequality. Scalar hemicontinuity identifies its residual. -/

@[expose] public noncomputable section
open Metric Set Filter InnerProductSpace
open scoped Topology InnerProductSpace

namespace PDELib.Variational.Reflexive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite-dimensional test space contains an exact Galerkin solution, even
when the norm of the ambient space does not come from an inner product. -/
theorem minty_galerkin (B : E → StrongDual ℝ E)
    (hhemi : ∀ x v, Tendsto (fun t : ℝ => B (x + t • v) v) (𝓝[>] 0) (𝓝 (B x v)))
    (hmono : ∀ x y, 0 ≤ (B x - B y) (x - y))
    (hcoerc : ∀ M : ℝ, ∃ r : ℝ, ∀ x : E, r ≤ ‖x‖ → M * ‖x‖ ≤ B x x)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] :
    ∃ u : V, ∀ y : V, B (u : E) (y : E) = 0 := by
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let e : H ≃L[ℝ] V := toEuclidean.symm
  let j : H →L[ℝ] E := V.subtypeL.comp e.toContinuousLinearMap
  let W (x : H) := (toDual ℝ H).symm ((B (j x)).comp j)
  have hp (x y : H) : inner ℝ (W x) y = B (j x) (j y) := toDual_symm_apply
  have hh (x v : H) : Tendsto (fun t : ℝ => inner ℝ (W (x + t • v)) v)
      (𝓝[>] 0) (𝓝 (inner ℝ (W x) v)) := by
    simpa only [hp, map_add, map_smul] using hhemi (j x) (j v)
  have hm (x y : H) : 0 ≤ inner ℝ (W x - W y) (x - y) := by
    rw [inner_sub_left, hp, hp, map_sub]
    exact hmono (j x) (j y)
  let C := ‖e.symm.toContinuousLinearMap‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hb (z : H) : ‖z‖ ≤ C * ‖j z‖ := by
    have hz := e.symm.toContinuousLinearMap.le_opNorm (e z)
    change ‖e.symm (e z)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖j z‖ at hz
    rw [e.symm_apply_apply] at hz
    exact hz.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _))
  have hc (M : ℝ) : ∃ r : ℝ, ∀ z : H, r ≤ ‖z‖ → M * ‖z‖ ≤ inner ℝ (W z) z := by
    obtain ⟨r, hr⟩ := hcoerc (max M 0 * C)
    refine ⟨C * r, fun z hz => ?_⟩
    have hrz := (mul_le_mul_iff_right₀ hC).mp (hz.trans (hb z))
    rw [hp]
    calc
      M * ‖z‖ ≤ max M 0 * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)
      _ ≤ max M 0 * (C * ‖j z‖) := mul_le_mul_of_nonneg_left (hb z) (le_max_right ..)
      _ = max M 0 * C * ‖j z‖ := (mul_assoc ..).symm
      _ ≤ B (j z) (j z) := hr _ hrz
  obtain ⟨x, hx⟩ := BrowderMinty.surjective_hemicontinuous W hh hm hc 0
  refine ⟨e x, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := e.surjective y
  change B (j x) (j z) = 0
  rw [← hp, hx, inner_zero_left]

/-- A monotone, scalar-hemicontinuous and coercive map from a real reflexive
normed space to its continuous dual attains every prescribed dual load. -/
theorem browderMinty_surjective (hE : IsReflexive E) (A : E → StrongDual ℝ E)
    (hhemi : ∀ x v, Tendsto (fun t : ℝ => A (x + t • v) v) (𝓝[>] 0) (𝓝 (A x v)))
    (hmono : ∀ x y, 0 ≤ (A x - A y) (x - y))
    (hcoerc : ∀ M : ℝ, ∃ r : ℝ, ∀ x : E, r ≤ ‖x‖ → M * ‖x‖ ≤ A x x) :
    Function.Surjective A := by
  classical
  intro f
  let B (x : E) := A x - f
  have hh (x v : E) : Tendsto (fun t : ℝ => B (x + t • v) v) (𝓝[>] 0) (𝓝 (B x v)) := by
    simpa only [B, sub_apply] using (hhemi x v).sub_const (f v)
  have hm (x y : E) : 0 ≤ (B x - B y) (x - y) := by
    simpa only [B, sub_sub_sub_cancel_right] using hmono x y
  have hc (M : ℝ) : ∃ r : ℝ, ∀ x : E, r ≤ ‖x‖ → M * ‖x‖ ≤ B x x := by
    obtain ⟨r, hr⟩ := hcoerc (M + ‖f‖)
    refine ⟨r, fun x hx => ?_⟩
    have h := hr x hx
    have hfx : f x ≤ ‖f‖ * ‖x‖ := (le_abs_self _).trans (f.le_opNorm x)
    rw [add_mul] at h
    change M * ‖x‖ ≤ A x x - f x
    linarith
  obtain ⟨r, hr⟩ := hc 1
  let R := max 1 r
  let K : Set (WeakDual ℝ (StrongDual ℝ E)) := WeakDual.toStrongDual ⁻¹' closedBall 0 R
  let S (y : E) : Set (WeakDual ℝ (StrongDual ℝ E)) := {z | z (B y) ≤ B y y}
  have hK : IsCompact K := WeakDual.isCompact_closedBall 0 R
  have hclosed (y : E) : IsClosed (S y) := isClosed_le (WeakDual.eval_continuous (B y)) continuous_const
  have hfin (s : Finset E) : (K ∩ ⋂ y ∈ s, S y).Nonempty := by
    let V := Submodule.span ℝ (s : Set E)
    obtain ⟨u, he⟩ := minty_galerkin B hh hm hc V
    have hu : ‖(u : E)‖ ≤ R := by
      by_contra! hlt
      have h := hr u ((le_max_right 1 r).trans hlt.le)
      rw [one_mul, he u] at h
      exact (zero_lt_one.trans_le ((le_max_left 1 r).trans hlt.le)).not_ge h
    refine ⟨StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ E (u : E)), ?_, ?_⟩
    · change NormedSpace.inclusionInDoubleDual ℝ E (u : E) ∈ closedBall 0 R
      exact (mem_closedBall_zero_iff (a := NormedSpace.inclusionInDoubleDual ℝ E (u : E)) (r := R)).mpr
        ((NormedSpace.double_dual_bound ℝ E (u : E)).trans hu)
    simp only [mem_iInter]
    intro y hy
    let v : V := ⟨y, Submodule.subset_span hy⟩
    have h := hm (u : E) y
    have hu0 := he u
    have hv0 : B (u : E) y = 0 := he v
    change B y (u : E) ≤ B y y
    simp only [sub_apply, map_sub] at h
    linarith
  obtain ⟨z, _, ht⟩ := hK.inter_iInter_nonempty S hclosed hfin
  obtain ⟨u, hu⟩ := hE z.toStrongDual
  have heval (l : StrongDual ℝ E) : l u = z l :=
    congrArg (fun g : StrongDual ℝ (StrongDual ℝ E) => g l) hu
  have hminty (y : E) : 0 ≤ B y (y - u) := by
    have h := mem_iInter.mp ht y
    change z (B y) ≤ B y y at h
    rwa [map_sub, sub_nonneg, heval]
  have hdir (v : E) : 0 ≤ B u v := by
    apply ge_of_tendsto (hh u v)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h := hminty (u + t • v)
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right h ht
  refine ⟨u, sub_eq_zero.mp ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have h := hdir (-v)
  rw [map_neg] at h
  exact le_antisymm (neg_nonneg.mp h) (hdir v)

/-- Strict monotonicity gives a unique solution for each dual load. -/
theorem browderMinty_existsUnique (hE : IsReflexive E) (A : E → StrongDual ℝ E)
    (hhemi : ∀ x v, Tendsto (fun t : ℝ => A (x + t • v) v) (𝓝[>] 0) (𝓝 (A x v)))
    (hstrict : ∀ x y, x ≠ y → 0 < (A x - A y) (x - y))
    (hcoerc : ∀ M : ℝ, ∃ r : ℝ, ∀ x : E, r ≤ ‖x‖ → M * ‖x‖ ≤ A x x)
    (f : StrongDual ℝ E) : ∃! u, A u = f := by
  have hm (x y : E) : 0 ≤ (A x - A y) (x - y) := by
    by_cases h : x = y
    · simp [h]
    · exact (hstrict x y h).le
  obtain ⟨u, hu⟩ := browderMinty_surjective hE A hhemi hm hcoerc f
  refine ⟨u, hu, fun y hy => ?_⟩
  by_contra hne
  simpa only [hy, hu, sub_self, zero_apply, lt_self_iff_false]
    using hstrict y u hne

end PDELib.Variational.Reflexive
