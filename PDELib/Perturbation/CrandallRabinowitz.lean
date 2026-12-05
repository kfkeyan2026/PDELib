module

public import PDELib.Perturbation.ImplicitFunction
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-! Simple-eigenvalue bifurcation after scalar Lyapunov–Schmidt reduction.
The reduced coordinates are (kernel amplitude, parameter). 
对于带一维核参数的约化方程，由横截条件得到非平凡分支与局部解分类。
-/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace PDELib.Perturbation.CrandallRabinowitz

/-- Derivative in the one-dimensional kernel direction. -/
def amplitudeDerivative (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ g z (1,0)

/-- Hadamard's divided equation, defined even on the trivial solution line. -/
def divided (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, amplitudeDerivative g (t*z.1,z.2)

@[simp] theorem divided_zero (g : ℝ × ℝ → ℝ) (p : ℝ) :
    divided g (0,p) = amplitudeDerivative g (0,p) := by simp [divided]

private theorem amplitudeDerivative_smooth {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (amplitudeDerivative g) :=
  (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- The divided equation is continuously differentiable for a C² residual. -/
theorem divided_smooth {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (divided g) := by
  have hI : ContDiff ℝ 1 (Function.uncurry (fun (z : ℝ × ℝ) (t : ℝ) =>
      amplitudeDerivative g (t*z.1,z.2))) := by
    have hm : ContDiff ℝ 1 (fun v : (ℝ × ℝ) × ℝ => (v.2*v.1.1,v.1.2)) := by fun_prop
    exact (amplitudeDerivative_smooth hg).comp hm
  change ContDiff ℝ 1 (fun z : ℝ × ℝ => ∫ t in (0:ℝ)..1, amplitudeDerivative g (t*z.1,z.2))
  simp only [intervalIntegral.integral_of_le zero_le_one]
  simpa only [WithTop.coe_one] using
    (hI.parametric_integral (μ := volume) (n := 1) (k := Icc (0:ℝ) 1)
      isCompact_Icc Ioc_subset_Icc_self (by simp))

/-- The actual integral quotient factors the residual, by the fundamental theorem of calculus. -/
theorem hadamard_factor {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (s p : ℝ) :
    g (s,p) - g (0,p) = s * divided g (s,p) := by
  have ht (t : ℝ) : HasDerivAt (fun u : ℝ => (u*s,p)) (s,0) t := by
    simpa using ((hasDerivAt_id t).mul_const s).prodMk (hasDerivAt_const t p)
  have hd (t : ℝ) :
      HasDerivAt (fun u : ℝ => g (u*s,p)) (s * amplitudeDerivative g (t*s,p)) t := by
    have hf := ((hg.differentiable (by norm_num)).differentiableAt (x := (t*s,p))).hasFDerivAt
    have hs : (s,(0:ℝ)) = s • ((1,0) : ℝ × ℝ) := by simp
    simpa only [Function.comp_def, hs, map_smul, smul_eq_mul, amplitudeDerivative] using
      hf.comp_hasDerivAt t (ht t)
  have hc : Continuous (fun t : ℝ => s * amplitudeDerivative g (t*s,p)) :=
    continuous_const.mul ((amplitudeDerivative_smooth hg).continuous.comp (by fun_prop))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => hd t) (hc.intervalIntegrable ..)
  simpa only [divided, intervalIntegral.integral_const_mul, one_mul, zero_mul] using h.symm

/-- A vanishing kernel eigenvalue with nonzero parameter derivative gives a C¹ curve
of nontrivial solutions for every sufficiently small nonzero amplitude. All nearby
solutions lie on that curve or on the trivial branch. -/
theorem bifurcation {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (p₀ : ℝ)
    (hline : ∀ p : ℝ, g (0,p) = 0)
    (hkernel : amplitudeDerivative g (0,p₀) = 0)
    (hcross : deriv (fun p => amplitudeDerivative g (0,p)) p₀ ≠ 0) :
    ∃ branch : ℝ → ℝ, branch 0 = p₀ ∧ ContDiffAt ℝ 1 branch 0 ∧
      (∀ᶠ s in 𝓝[≠] (0:ℝ), s ≠ 0 ∧ g (s,branch s) = 0) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (0,p₀), g z = 0 ↔ z.1 = 0 ∨ branch z.1 = z.2 := by
  let A := fderiv ℝ (divided g) (0,p₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hp : HasDerivAt (fun p : ℝ => ((0:ℝ),p)) (0,1) p₀ := by
    exact (hasDerivAt_const p₀ (0:ℝ)).prodMk (hasDerivAt_id p₀)
  have hq := (((divided_smooth hg).differentiable (by norm_num)).differentiableAt
    (x := (0,p₀))).hasFDerivAt.comp_hasDerivAt p₀ hp
  have hA : deriv (fun p => amplitudeDerivative g (0,p)) p₀ = A 1 := by
    simpa only [Function.comp_def, divided_zero, A, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply] using hq.deriv
  have hn : A 1 ≠ 0 := hA ▸ hcross
  have hi : A.IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (A 1) hn), ?_⟩
    apply ContinuousLinearMap.ext_ring
    simp
  obtain ⟨b,hb,hs,hclass,hreg,_⟩ := exists_local_zero_branch
    (divided_smooth hg).contDiffAt (by norm_num) (by simpa using hkernel : divided g (0,p₀) = 0) hi
  have hfac (s p : ℝ) : g (s,p) = s * divided g (s,p) := by
    simpa [hline] using hadamard_factor hg s p
  refine ⟨b,hb,hreg,?_,?_⟩
  · filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hz hn
    exact ⟨hn, by rw [hfac,hz,mul_zero]⟩
  · filter_upwards [hclass] with z hz
    rcases z with ⟨s,p⟩
    simp only [hfac, mul_eq_zero, hz]

end PDELib.Perturbation.CrandallRabinowitz
