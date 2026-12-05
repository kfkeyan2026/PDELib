module

public import PDELib.Perturbation.CrandallRabinowitz
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Scalar bifurcation of a local reduced germ 
在局部二阶可微及横截条件下构造并分类一维约化方程的分支。
-/
@[expose] public noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace PDELib.Perturbation.CrandallRabinowitz

private theorem globalize {g : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hg : ContDiffAt ℝ 2 g z) :
    ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ 2 G ∧ G =ᶠ[𝓝 z] g := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hg.eventually (by norm_num))
  let b : ContDiffBump z := ⟨r/4,r/2,by positivity,by linarith⟩
  refine ⟨fun y => b y * g y, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ tsupport b
    · rw [b.tsupport_eq] at hy
      exact b.contDiffAt.mul (hs (closedBall_subset_ball (half_lt_self hr) hy))
    · apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ))
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with x hx
      simp [hx]
  · filter_upwards [b.eventuallyEq_one] with y hy
    simp [hy]

/-- A reduced residual needs only local C² regularity and a local trivial
branch. This form applies to residuals produced by the implicit function theorem. -/
theorem bifurcation_local {g : ℝ × ℝ → ℝ} (p₀ : ℝ) (hg : ContDiffAt ℝ 2 g (0,p₀))
    (hline : ∀ᶠ p in 𝓝 p₀, g (0,p) = 0)
    (hkernel : amplitudeDerivative g (0,p₀) = 0)
    (hcross : deriv (fun p => amplitudeDerivative g (0,p)) p₀ ≠ 0) :
    ∃ branch : ℝ → ℝ, branch 0 = p₀ ∧ ContDiffAt ℝ 1 branch 0 ∧
      (∀ᶠ s in 𝓝[≠] (0:ℝ), s ≠ 0 ∧ g (s,branch s) = 0) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (0,p₀), g z = 0 ↔ z.1 = 0 ∨ branch z.1 = z.2 := by
  obtain ⟨G,hG,he⟩ := globalize hg
  let G₀ := fun z : ℝ × ℝ => G z - G (0,z.2)
  have smooth : ContDiff ℝ 2 G₀ := hG.sub (hG.comp (contDiff_const.prodMk contDiff_snd))
  have line : Tendsto (fun p : ℝ => ((0:ℝ),p)) (𝓝 p₀) (𝓝 (0,p₀)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hgerm : G₀ =ᶠ[𝓝 (0,p₀)] g := by
    have he₀ := he.comp_tendsto line
    have hvan : ∀ᶠ p in 𝓝 p₀, G (0,p) = 0 := by
      filter_upwards [he₀,hline] with p hp h
      exact hp.trans h
    filter_upwards [he, (continuous_snd.tendsto (0,p₀)).eventually hvan] with q hq h0
    simp only [G₀,h0,sub_zero,hq]
  have hamp : amplitudeDerivative G₀ =ᶠ[𝓝 (0,p₀)] amplitudeDerivative g :=
    hgerm.eventuallyEq_nhds.mono fun _ h => congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A (1,0)) h.fderiv_eq
  have hk := hamp.self_of_nhds.trans hkernel
  have heder : deriv (fun p => amplitudeDerivative G₀ (0,p)) p₀ =
      deriv (fun p => amplitudeDerivative g (0,p)) p₀ := (hamp.comp_tendsto line).deriv_eq
  obtain ⟨b,hb,hbreg,hsol,hclass⟩ :=
    bifurcation smooth p₀ (fun p => sub_self _) hk (heder ▸ hcross)
  refine ⟨b,hb,hbreg,?_,?_⟩
  · have hpath : Tendsto (fun s : ℝ => (s,b s)) (𝓝 0) (𝓝 (0,p₀)) := by
      simpa only [hb,id_eq] using (tendsto_id.prodMk_nhds hbreg.continuousAt)
    filter_upwards [hsol,(hgerm.comp_tendsto hpath).filter_mono nhdsWithin_le_nhds] with s hs he'
    exact ⟨hs.1,he'.symm.trans hs.2⟩
  · filter_upwards [hclass,hgerm] with z hz he'
    exact he' ▸ hz

end PDELib.Perturbation.CrandallRabinowitz
