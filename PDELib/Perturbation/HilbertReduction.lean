module

public import PDELib.Perturbation.LyapunovSchmidt
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Tactic

/-! # Lyapunov–Schmidt reduction with orthogonal Hilbert coordinates 
对实 Hilbert 空间闭值域自伴线性化，构造核与补空间上的局部约化。
-/

@[expose] public noncomputable section
open ContinuousLinearMap Filter Set
open scoped Topology ContDiff
namespace PDELib.Perturbation.HilbertReduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Addition of the kernel and its orthogonal complement is a linear homeomorphism. -/
def coordinates (T : H →L[ℝ] H) : (T.ker × T.kerᗮ) ≃L[ℝ] H :=
  T.ker.prodEquivOfIsTopCompl _ T.ker.isTopCompl_orthogonal

theorem coordinates_apply (T : H →L[ℝ] H) (q : T.ker × T.kerᗮ) :
    coordinates T q = (q.1 : H) + q.2 := rfl

/-- Closed range upgrades the adjoint closure identity to an exact equality. -/
theorem range_eq_complement (T : H →L[ℝ] H) (hself : T.adjoint = T)
    (hc : IsClosed (T.range : Set H)) : T.range = T.kerᗮ := by
  rw [T.orthogonal_ker, hself, hc.submodule_topologicalClosure_eq]

/-- The projected linearization on the kernel complement. -/
def complementMap (T : H →L[ℝ] H) : T.kerᗮ →L[ℝ] T.kerᗮ :=
  T.kerᗮ.orthogonalProjectionOnto ∘L T ∘L T.kerᗮ.subtypeL

theorem complementMap_isInvertible (T : H →L[ℝ] H) (hself : T.adjoint = T)
    (hc : IsClosed (T.range : Set H)) : (complementMap T).IsInvertible := by
  have hr := range_eq_complement T hself hc
  have hp (x : H) : (T.kerᗮ.orthogonalProjectionOnto (T x) : H) = T x :=
    T.kerᗮ.starProjection_eq_self_iff.mpr (hr ▸ LinearMap.mem_range_self T.toLinearMap x)
  have hk : (complementMap T).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have he := congrArg Subtype.val hx
    change (T.kerᗮ.orthogonalProjectionOnto (T x) : H) = 0 at he
    rw [hp] at he
    exact Subtype.ext (Submodule.disjoint_def.mp T.ker.orthogonal_disjoint (x : H) he x.property)
  have hs : (complementMap T).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨x, hx⟩ : (y : H) ∈ T.range := hr.symm ▸ y.property
    refine ⟨T.kerᗮ.orthogonalProjectionOnto x, Subtype.ext ?_⟩
    change (T.kerᗮ.orthogonalProjectionOnto (T (T.kerᗮ.orthogonalProjectionOnto x)) : H) = y
    rw [hp, ← hx]
    have h := congrArg T (T.ker.starProjection_add_starProjection_orthogonal x)
    change T ((T.ker.orthogonalProjectionOnto x : H) + (T.kerᗮ.orthogonalProjectionOnto x : H)) = T x at h
    rwa [map_add, (show T (T.ker.orthogonalProjectionOnto x) = 0 from
      (T.ker.orthogonalProjectionOnto x).property), zero_add] at h
  exact ⟨ContinuousLinearEquiv.ofBijective (complementMap T) hk hs, rfl⟩



variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Differential of the kernel/complement parametrization, with the parameter unchanged. -/
def variation (T : H →L[ℝ] H) : ((P × T.ker) × T.kerᗮ) →L[ℝ] (P × H) :=
  ((fst ℝ P T.ker).comp (fst ℝ (P × T.ker) T.kerᗮ)).prod
    ((T.ker.subtypeL.comp (snd ℝ P T.ker)).coprod T.kerᗮ.subtypeL)

/-- Original parameter and state corresponding to (parameter, kernel direction, complement). -/
def point (T : H →L[ℝ] H) (u₀ : H) (q : (P × T.ker) × T.kerᗮ) : P × H :=
  (0, u₀) + variation T q

omit [CompleteSpace H] in
theorem point_apply (T : H →L[ℝ] H) (u₀ : H) (q : (P × T.ker) × T.kerᗮ) :
    point T u₀ q = (q.1.1, u₀ + ((q.1.2 : H) + q.2)) := by
  simp [point, variation]

/-- The part of the residual in the complementary range. -/
def rangePart (T : H →L[ℝ] H) (f : P × H → H) (u₀ : H) (q : (P × T.ker) × T.kerᗮ) : T.kerᗮ :=
  T.kerᗮ.orthogonalProjectionOnto (f (point T u₀ q))

/-- The remaining equation valued in the kernel. For a Fredholm derivative this
is a finite-dimensional equation. -/
def obstruction (T : H →L[ℝ] H) (f : P × H → H) (u₀ : H) (q : (P × T.ker) × T.kerᗮ) : T.ker :=
  T.ker.orthogonalProjectionOnto (f (point T u₀ q))

variable [CompleteSpace P]

/-- Local reduction of a nonlinear original equation. The projected derivative
is derived from self-adjointness and closed range. The branch and its reduced
equation retain the full input regularity near the base point. -/
theorem reduction (T : H →L[ℝ] H) (hself : T.adjoint = T) (hc : IsClosed (T.range : Set H))
    (f : P × H → H) (p₀ : P) (u₀ : H) {n : ℕ∞ω} (hn : n ≠ 0)
    (hf : ContDiffAt ℝ n f (p₀,u₀)) (hzero : f (p₀,u₀) = 0)
    (hder : fderiv ℝ f (p₀,u₀) ∘L inr ℝ P H = T) :
    ∃ w : P × T.ker → T.kerᗮ, w (p₀,0) = 0 ∧ ContDiffAt ℝ n w (p₀,0) ∧
      ContDiffAt ℝ n (fun a => obstruction T f u₀ (a,w a)) (p₀,0) ∧
      (∀ᶠ a in 𝓝 (p₀,0), rangePart T f u₀ (a,w a) = 0) ∧
      ∀ᶠ q in 𝓝 ((p₀,0),0), f (point T u₀ q) = 0 ↔
        w q.1 = q.2 ∧ obstruction T f u₀ (q.1,w q.1) = 0 := by
  let b : (P × T.ker) × T.kerᗮ := ((p₀,0),0)
  have hb : point T u₀ b = (p₀,u₀) := by simp [point_apply,b]
  have hpt : ContDiff ℝ n (point (P := P) T u₀) :=
    contDiff_const.add (variation (P := P) T).contDiff
  have hpt' : HasFDerivAt (point T u₀) (variation (P := P) T) b := by
    exact ((variation (P := P) T).hasFDerivAt (x := b)).const_add ((0 : P),u₀)
  have hff : ContDiffAt ℝ n f (point T u₀ b) := hb ▸ hf
  have hr := T.kerᗮ.orthogonalProjectionOnto.contDiff.contDiffAt.comp b
    (hff.comp b hpt.contDiffAt)
  have hd := T.kerᗮ.orthogonalProjectionOnto.hasFDerivAt.comp b
    ((hff.differentiableAt hn).hasFDerivAt.comp b hpt')
  have hblock : fderiv ℝ (rangePart T f u₀) b ∘L inr ℝ (P × T.ker) T.kerᗮ =
      complementMap T := by
    rw [show fderiv ℝ (rangePart T f u₀) b = _ from hd.fderiv]
    ext x
    have hx := congrArg (fun A : H →L[ℝ] H => A (x : H)) hder
    simp only [comp_apply, inr_apply] at hx
    simp [variation, complementMap, hb, hx]
  obtain ⟨w, hw, hsolve, hclass, hreg, _⟩ := PDELib.Perturbation.exists_local_zero_branch
    (F := rangePart T f u₀) (p₀ := (p₀,0)) (u₀ := 0) hr hn
    (by simp [rangePart, point_apply, hzero]) (hblock ▸ complementMap_isInvertible T hself hc)
  refine ⟨w,hw,hreg,?_,hsolve,?_⟩
  · have hg : ContDiffAt ℝ n (obstruction T f u₀) b :=
      T.ker.orthogonalProjectionOnto.contDiff.contDiffAt.comp b (hff.comp b hpt.contDiffAt)
    have h := (show ContDiffAt ℝ n (obstruction T f u₀) ((p₀,0),w (p₀,0)) by rwa [hw]).comp
      (f := fun a => (a,w a)) (p₀,0) (contDiffAt_id.prodMk hreg)
    exact h
  · filter_upwards [hclass] with q hq
    constructor
    · intro he
      have h1 : rangePart T f u₀ q = 0 := by simp [rangePart,he]
      have h2 := hq.mp h1
      exact ⟨h2, by rw [h2]; simpa [obstruction] using congrArg T.ker.orthogonalProjectionOnto he⟩
    · rintro ⟨hwq,hobs⟩
      have hrange := hq.mpr hwq
      rw [hwq] at hobs
      have Hs := T.ker.starProjection_add_starProjection_orthogonal (f (point T u₀ q))
      change (obstruction T f u₀ q : H) + (rangePart T f u₀ q : H) = _ at Hs
      simpa only [hobs,hrange,Submodule.coe_zero,add_zero] using Hs.symm

end PDELib.Perturbation.HilbertReduction
