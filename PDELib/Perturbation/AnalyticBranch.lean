module

public import PDELib.Perturbation.ImplicitFunction
public import Mathlib.Analysis.Analytic.Composition

/-! 解析扰动分支及其各阶 Taylor 余项。 -/
public section
open Filter Asymptotics
open scoped Topology ContDiff
namespace PDELib.Perturbation.AnalyticBranch

/-- A nonsingular analytic equation has a locally unique analytic branch. One
convergent multilinear series gives all its Taylor approximations. -/
theorem exists_branch {𝕜 P X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {F : P × X → Y} {a : P} {b : X} (hF : AnalyticAt 𝕜 F (a,b))
    (hz : F (a,b) = 0)
    (hi : (fderiv 𝕜 F (a,b) ∘L ContinuousLinearMap.inr 𝕜 P X).IsInvertible) :
    ∃ (u : P → X) (c : FormalMultilinearSeries 𝕜 P X), u a = b ∧
      (∀ᶠ p in 𝓝 a, F (p,u p) = 0) ∧
      (∀ᶠ v in 𝓝 (a,b), F v = 0 ↔ u v.1 = v.2) ∧ HasFPowerSeriesAt u c a ∧
      ∀ n : ℕ, (fun h => u (a+h) - c.partialSum n h) =O[𝓝 0] (fun h : P => ‖h‖^n) := by
  obtain ⟨u,hu,hs,hiff,hd,_⟩ := exists_local_zero_branch (n := ω) hF.contDiffAt (by simp) hz hi
  obtain ⟨c,hc⟩ := hd.analyticAt
  exact ⟨u,c,hu,hs,hiff,hc,hc.isBigO_sub_partialSum_pow⟩

end PDELib.Perturbation.AnalyticBranch
