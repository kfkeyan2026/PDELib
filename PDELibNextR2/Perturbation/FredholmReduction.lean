module

public import PDELib.Perturbation.ImplicitFunction
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Tactic

/-! # Banach–Fredholm Lyapunov–Schmidt reduction
从原方程状态偏导的 Fredholm 性自行选取拓扑补空间并解出值域方程。
The domain and codomain are arbitrary real Banach spaces; the kernel and
cokernel can have different dimensions. -/
@[expose] public noncomputable section
open ContinuousLinearMap Filter Set
open scoped Topology ContDiff
namespace PDELib.Perturbation.FredholmReduction
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {T : E →L[ℝ] F}

/-- Coordinates recovered from the Fredholm derivative itself. -/
def splitting (h : T.IsFredholm) : FredholmPackage T := h.nonempty_fredholmPackage.some

/-- The finite-dimensional coordinate in the codomain. -/
def obstruction (D : FredholmPackage T) : F →L[ℝ] D.decCodom.X₀ :=
  D.decCodom.X₀.projectionOntoL D.decCodom.X₁ D.decCodom.isTopCompl.symm

/-- Addition of the kernel and its closed complement, with external parameter retained. -/
def coordinates (D : FredholmPackage T) : ((P × D.decDom.X₀) × D.decDom.X₁) →L[ℝ] (P × E) :=
  ((fst ℝ P D.decDom.X₀).comp (fst ℝ (P × D.decDom.X₀) D.decDom.X₁)).prod
    ((D.decDom.X₀.subtypeL.comp (snd ℝ P D.decDom.X₀)).coprod D.decDom.X₁.subtypeL)

/-- Return to the original physical variables around the initial state. -/
def point (D : FredholmPackage T) (u₀ : E) (q : (P × D.decDom.X₀) × D.decDom.X₁) : P × E :=
  (0,u₀) + coordinates D q

theorem point_apply (D : FredholmPackage T) (u₀ : E) (q : (P × D.decDom.X₀) × D.decDom.X₁) :
    point D u₀ q = (q.1.1,u₀ + ((q.1.2 : E) + q.2)) := by simp [point,coordinates]

/-- The essential linearized block is the actual restricted state derivative. -/
theorem projected_block (D : FredholmPackage T) :
    D.decCodom.proj ∘L T ∘L D.decDom.X₁.subtypeL = (D.equiv : D.decDom.X₁ →L[ℝ] D.decCodom.X₁) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [D.equiv_eq_restrict]
  change D.decCodom.proj (T x) = ⟨_,D.mapsTo x.property⟩
  exact Submodule.projectionOntoL_apply_left D.decCodom.isTopCompl (⟨_,D.mapsTo x.property⟩ : D.decCodom.X₁)

variable [CompleteSpace P] [CompleteSpace E] [CompleteSpace F]

/-- A local nonlinear Banach–Fredholm equation is equivalent to a finite-dimensional
obstruction and a unique complement graph, with the original regularity order.
Only Fredholmness of the actual state derivative is assumed. -/
theorem reduction (hT : T.IsFredholm) (f : P × E → F) (p₀ : P) (u₀ : E)
    {n : ℕ∞ω} (hn : n ≠ 0) (hf : ContDiffAt ℝ n f (p₀,u₀)) (hz : f (p₀,u₀) = 0)
    (hder : fderiv ℝ f (p₀,u₀) ∘L inr ℝ P E = T) :
    let D := splitting hT
    ∃ w : P × D.decDom.X₀ → D.decDom.X₁,
      w (p₀,0) = 0 ∧ ContDiffAt ℝ n w (p₀,0) ∧
      ContDiffAt ℝ n (fun z => obstruction D (f (point D u₀ (z,w z)))) (p₀,0) ∧
      (∀ᶠ z in 𝓝 (p₀,0), D.decCodom.proj (f (point D u₀ (z,w z))) = 0) ∧
      ∀ᶠ q in 𝓝 ((p₀,0),0), f (point D u₀ q) = 0 ↔
        w q.1 = q.2 ∧ obstruction D (f (point D u₀ (q.1,w q.1))) = 0 := by
  let D := splitting hT
  let : CompleteSpace D.decDom.X₀ := D.decDom.isTopCompl.isClosed'.completeSpace_coe
  let : CompleteSpace D.decDom.X₁ := D.decDom.isTopCompl.isClosed.completeSpace_coe
  let : CompleteSpace D.decCodom.X₁ := D.decCodom.isTopCompl.isClosed.completeSpace_coe
  let b : (P × D.decDom.X₀) × D.decDom.X₁ := ((p₀,0),0)
  let G (q : (P × D.decDom.X₀) × D.decDom.X₁) := D.decCodom.proj (f (point D u₀ q))
  have hb : point D u₀ b = (p₀,u₀) := by simp [point_apply,b]
  have hpt : ContDiff ℝ n (point (P := P) D u₀) := contDiff_const.add (coordinates (P := P) D).contDiff
  have hdpt : HasFDerivAt (point D u₀) (coordinates D) b :=
    ((coordinates (P := P) D).hasFDerivAt (x := b)).const_add ((0:P),u₀)
  have hff : ContDiffAt ℝ n f (point D u₀ b) := hb ▸ hf
  have hG : ContDiffAt ℝ n G b := D.decCodom.proj.contDiff.contDiffAt.comp b
    (hff.comp b hpt.contDiffAt)
  have hd := D.decCodom.proj.hasFDerivAt.comp b ((hff.differentiableAt hn).hasFDerivAt.comp b hdpt)
  have hblock : fderiv ℝ G b ∘L inr ℝ (P × D.decDom.X₀) D.decDom.X₁ =
      (D.equiv : D.decDom.X₁ →L[ℝ] D.decCodom.X₁) := by
    rw [show fderiv ℝ G b = _ from hd.fderiv, ← projected_block D]
    ext x
    have hx := congrArg (fun L : E →L[ℝ] F => L (x : E)) hder
    simp only [comp_apply,inr_apply] at hx
    simp [coordinates, hb, hx]
  obtain ⟨w,hw,hsolve,hclass,hreg,_⟩ := PDELib.Perturbation.exists_local_zero_branch
    (F := G) (p₀ := (p₀,0)) (u₀ := 0) hG hn (by simp [G,point_apply,hz])
    (hblock ▸ (show ((D.equiv : D.decDom.X₁ →L[ℝ] D.decCodom.X₁)).IsInvertible from ⟨_,rfl⟩))
  refine ⟨w,hw,hreg,?_,hsolve,?_⟩
  · have hh : ContDiffAt ℝ n (fun q => obstruction D (f (point D u₀ q))) b :=
      (obstruction D).contDiff.contDiffAt.comp b (hff.comp b hpt.contDiffAt)
    have ha : ContDiffAt ℝ n (fun q => obstruction D (f (point D u₀ q))) ((p₀,0),w (p₀,0)) := by rwa [hw]
    exact ha.comp (f := fun z => (z,w z)) (p₀,0) (contDiffAt_id.prodMk hreg)
  · filter_upwards [hclass] with q hq
    constructor
    · intro h
      change f (point D u₀ q) = 0 at h
      have hwq := hq.mp (show G q = 0 from (congrArg D.decCodom.proj h).trans (map_zero _))
      refine ⟨hwq,?_⟩
      rw [hwq]
      exact (congrArg (obstruction D) h).trans (map_zero _)
    · rintro ⟨hwq,ho⟩
      rw [hwq] at ho
      exact Submodule.disjoint_def.mp D.decCodom.isTopCompl.isCompl.disjoint _
        ((Submodule.projectionOntoL_apply_eq_zero_iff D.decCodom.isTopCompl.symm).mp ho)
        ((Submodule.projectionOntoL_apply_eq_zero_iff D.decCodom.isTopCompl).mp (hq.mpr hwq))

end PDELib.Perturbation.FredholmReduction
