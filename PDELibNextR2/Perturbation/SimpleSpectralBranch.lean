module
public import PDELibNextR2.Perturbation.SimpleSpectralChart
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Analytic eigenvalue and normalized eigenvector under bounded perturbations
The Taylor series follows from the original operator equation and its simple
isolated eigenvalue. Only the unperturbed operator need be self-adjoint. -/
@[expose] public noncomputable section
open ContinuousLinearMap InnerProductSpace Filter
open scoped Topology ContDiff
namespace PDELib.Perturbation.SimpleSpectralChart
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded operator perturbation of an isolated simple self-adjoint
eigenvalue has a locally unique normalized spectral branch, analytic with
respect to the full operator-norm parameter. -/
theorem analytic_branch (T : H →L[ℝ] H) (hself : T.adjoint = T)
    (hc : IsClosed (T.range : Set H)) (e : ℝ ≃L[ℝ] T.ker) :
    ∃ (l : (H →L[ℝ] H) → ℝ) (w : (H →L[ℝ] H) → T.kerᗮ),
      l 0 = 0 ∧ w 0 = 0 ∧ AnalyticAt ℝ l 0 ∧ AnalyticAt ℝ w 0 ∧
      (∀ᶠ S in 𝓝 (0 : H →L[ℝ] H), (T+S) ((e 1 : H) + w S) = l S • ((e 1 : H) + w S)) ∧
      ∀ᶠ q in 𝓝 ((0 : H →L[ℝ] H),(0 : ℝ × T.kerᗮ)),
        (T+q.1) ((e 1 : H) + q.2.2) = q.2.1 • ((e 1 : H) + q.2.2) ↔
        l q.1 = q.2.1 ∧ w q.1 = q.2.2 := by
  let v : H := e 1
  have hv : T v = 0 := (e 1).property
  have hzero : residual T v (0,0) = 0 := by simp [residual]
  obtain ⟨u,c,hu,hs,he,ha,_⟩ := AnalyticBranch.exists_branch (analytic_residual T v) hzero
    (by rw [state_derivative]; exact block_invertible T hself hc e)
  have hres (S : H →L[ℝ] H) (q : ℝ × T.kerᗮ) : residual T v (S,q) = 0 ↔
      (T+S) (v+q.2) = q.1 • (v+q.2) := by simp [residual,sub_eq_zero,hv,map_add,add_left_comm]
  refine ⟨fun S => (u S).1,fun S => (u S).2,congrArg Prod.fst hu,congrArg Prod.snd hu,
    analyticAt_fst.comp ha.analyticAt,analyticAt_snd.comp ha.analyticAt,?_,?_⟩
  · exact hs.mono fun S h => (hres S _).mp h
  · filter_upwards [he] with q hq
    exact (hres q.1 q.2).symm.trans (hq.trans Prod.ext_iff)

end PDELib.Perturbation.SimpleSpectralChart
