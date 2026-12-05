module

public import PDELib.FunctionSpaces.Sobolev.ZeroTrace
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! A nonzero compactly supported Sobolev test on any nonempty Euclidean open set. 
在非空欧氏开集上构造具有非零函数值类的零迹测试函数。
-/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PDELib.FunctionSpaces.Sobolev.H10

/-- A compact smooth bump inside a nonempty open domain yields a nonzero element
of the public zero-trace space with strictly nonzero L² image, in every dimension. -/
theorem exists_toL2_ne_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) : ∃ u : H10 hΩ, toL2 hΩ u ≠ 0 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨f,hs,hc,hf,_,hx₁⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hΩ.mem_nhds hx)
  let φ : H1Test Ω := ⟨f,hf,hc,hs⟩
  let u : H10 hΩ := ⟨φ.toH1 hΩ,(smoothH1Submodule hΩ).le_topologicalClosure ⟨φ,rfl⟩⟩
  refine ⟨u,fun hz => ?_⟩
  have hv : (toL2 hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] f :=
    φ.toH1_toL2_ae hΩ
  rw [hz] at hv
  have hz' := hv.symm.trans (Lp.coeFn_zero ℝ 2 (volume.restrict Ω))
  have hp := Measure.eqOn_open_of_ae_eq hz' hΩ hf.continuous.continuousOn continuousOn_const hx
  change f x = 0 at hp
  exact one_ne_zero (hx₁.symm.trans hp)

end PDELib.FunctionSpaces.Sobolev.H10
