module

public import PDELib.Perturbation.CrandallRabinowitz
public import PDELib.Examples.PrincipalEigenvalue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The first sine branch for a nonlocal Kirchhoff Dirichlet equation. The diffusion
depends on the total gradient energy of the unknown on (0,π). 
对一维 Kirchhoff 边值问题分类正弦模态，并给出首个临界参数附近的解分支。
-/
@[expose] public section
noncomputable section
open Set Real Filter
open scoped Topology ContDiff

namespace PDELib.Examples.KirchhoffBifurcation

/-- The energy-dependent diffusivity 1 + (2/π) ∫₀^π |u'|². -/
def diffusion (u : ℝ → ℝ) : ℝ :=
  1 + (2/π) * ∫ x in (0:ℝ)..π, (deriv u x)^2

/-- Homogeneous endpoint values and the classical Kirchhoff equation. -/
def IsSolution (p : ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = 0 ∧ u π = 0 ∧ ∀ x ∈ Icc 0 π, -(diffusion u) * deriv (deriv u) x = p * u x

/-- A multiple of the first Dirichlet mode. -/
def mode (s x : ℝ) : ℝ := s * sin x

/-- Residual amplitude after restricting the Kirchhoff operator to its invariant sine line. -/
def reduced (z : ℝ × ℝ) : ℝ := z.1 * (1+z.1^2-z.2)

private theorem mode_deriv (s : ℝ) : deriv (mode s) = fun x => s * cos x := by
  funext x
  exact ((hasDerivAt_sin x).const_mul s).deriv

private theorem mode_second (s x : ℝ) : deriv (deriv (mode s)) x = s * (-sin x) := by
  rw [mode_deriv]
  exact ((hasDerivAt_cos x).const_mul s).deriv

theorem mode_diffusion (s : ℝ) : diffusion (mode s) = 1+s^2 := by
  simp only [diffusion,mode_deriv,mul_pow,intervalIntegral.integral_const_mul]
  simp [integral_cos_sq]
  field_simp

/-- The scalar residual characterizes exactly which first-mode profiles solve the PDE. -/
theorem mode_solution_iff (s p : ℝ) : IsSolution p (mode s) ↔ reduced (s,p) = 0 := by
  constructor
  · intro h
    have he := h.2.2 (π/2) ⟨by positivity, by linarith [pi_pos]⟩
    simp only [mode_diffusion,mode_second, mode, sin_pi_div_two, mul_one] at he
    dsimp [reduced]
    nlinarith
  · intro hz
    refine ⟨by simp [mode], by simp [mode],?_⟩
    intro x _
    simp only [mode_diffusion,mode_second,mode]
    have hfac : (1+s^2)*s = p*s := by dsimp [reduced] at hz; nlinarith
    linear_combination sin x * hfac

/-- All nonzero amplitudes give exact nonzero solutions at parameter 1+s². -/
theorem exact_branch {s : ℝ} (hs : s ≠ 0) :
    IsSolution (1+s^2) (mode s) ∧ ∃ x ∈ Ioo 0 π, mode s x ≠ 0 := by
  refine ⟨(mode_solution_iff ..).mpr (by simp [reduced]),π/2,⟨by positivity, by linarith [pi_pos]⟩,?_⟩
  simpa [mode] using hs

private theorem kernel_value (p : ℝ) :
    PDELib.Perturbation.CrandallRabinowitz.amplitudeDerivative reduced (0,p) = 1-p := by
  have hgs : DifferentiableAt ℝ reduced (0,p) := by unfold reduced; fun_prop
  have hs : HasDerivAt (fun s : ℝ => (s,p)) (1,0) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 p)
  have he := (hgs.hasFDerivAt.comp_hasDerivAt 0 hs).deriv
  have hpoly := ((hasDerivAt_id (0:ℝ)).mul
    (((((hasDerivAt_id (0:ℝ)).pow 2).const_add 1).sub_const p))).deriv
  simpa [PDELib.Perturbation.CrandallRabinowitz.amplitudeDerivative, Function.comp_def, reduced]
    using he.symm.trans hpoly

/-- Applying the scalar-reduced bifurcation theorem gives local classification on the
invariant sine line in terms of the original nonlocal boundary-value problem. -/
theorem local_bifurcation :
    ∃ branch : ℝ → ℝ, branch 0 = 1 ∧ ContDiffAt ℝ 1 branch 0 ∧
      (∀ᶠ s in 𝓝[≠] (0:ℝ), s ≠ 0 ∧ IsSolution (branch s) (mode s)) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (0,1), IsSolution z.2 (mode z.1) ↔ z.1 = 0 ∨ branch z.1 = z.2 := by
  simp only [mode_solution_iff, Prod.mk.eta]
  apply PDELib.Perturbation.CrandallRabinowitz.bifurcation
  · unfold reduced; fun_prop
  · simp [reduced]
  · simp [kernel_value]
  · simp only [kernel_value]
    simp

/-- Classification among all classical solutions below the second linear eigenvalue.
Equality of profiles is asserted on the physical domain. -/
theorem classify_below_four {p : ℝ} (hp : p < 4) {u : ℝ → ℝ}
    (hreg : ContDiff ℝ 2 u) (hu : IsSolution p u) :
    (∀ x ∈ Icc 0 π, u x = 0) ∨
      ∃ s : ℝ, s ≠ 0 ∧ p = 1+s^2 ∧ ∀ x ∈ Icc 0 π, u x = mode s x := by
  by_cases hn : ∃ x ∈ Ioo 0 π, u x ≠ 0
  · right
    have ha : 1 ≤ diffusion u := by
      unfold diffusion
      have hI : 0 ≤ ∫ x in (0:ℝ)..π, (deriv u x)^2 :=
        intervalIntegral.integral_nonneg pi_pos.le fun _ _ => sq_nonneg _
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) hI)
    have ha₀ : 0 < diffusion u := by linarith
    have hd : ContDiff ℝ 1 (deriv u) := hreg.deriv'
    have he : PDELib.Examples.PrincipalEigenvalue.DirichletMode π (diffusion u) 0 p u (deriv u) := by
      refine ⟨hu.1,hu.2.1,?_⟩
      intro x hx
      refine ⟨(hreg.differentiable (by norm_num) x).hasDerivAt,?_⟩
      have H : deriv (deriv u) x = (0-p)/diffusion u * u x := by
        field_simp [ha₀.ne']
        linarith [hu.2.2 x hx]
      exact H ▸ (hd.differentiable (by norm_num) x).hasDerivAt
    have hg : p < 0 + diffusion u * (2*π/π)^2 := by
      have h : 2*π/π = 2 := by field_simp
      rw [h]
      linarith
    obtain ⟨hparam,hshape⟩ := PDELib.Examples.PrincipalEigenvalue.below_second pi_pos ha₀ he hn hg
    let s := deriv u 0
    have hf (x : ℝ) (hx : x ∈ Icc 0 π) : u x = mode s x := by
      simpa [mode,s,pi_ne_zero] using hshape x hx
    have hA : diffusion u = diffusion (mode s) := by
      unfold diffusion
      congr 2
      apply intervalIntegral.integral_congr_Ioo_of_le pi_pos.le
      intro x hx
      have hev : u =ᶠ[𝓝 x] mode s := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact hf y ⟨hy.1.le,hy.2.le⟩
      exact congrArg (fun d : ℝ => d^2) hev.deriv_eq
    refine ⟨s,?_,?_,hf⟩
    · intro hz
      obtain ⟨x,hx,hux⟩ := hn
      exact hux (by simpa [mode,hz] using hf x ⟨hx.1.le,hx.2.le⟩)
    · simpa [PDELib.Examples.PrincipalEigenvalue.principal,pi_ne_zero,hA,mode_diffusion] using hparam
  · left
    intro x hx
    rcases hx.1.eq_or_lt with h0 | h0
    · simpa [← h0] using hu.1
    rcases hx.2.eq_or_lt with hπ | hπ
    · simpa [hπ] using hu.2.1
    by_contra hux
    exact hn ⟨x,⟨h0,hπ⟩,hux⟩

end PDELib.Examples.KirchhoffBifurcation
