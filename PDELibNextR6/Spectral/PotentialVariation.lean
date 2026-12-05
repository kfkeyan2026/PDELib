module
public import PDELibNextR6.Spectral.PotentialBranch
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Hellmann–Feynman formula for the constructed variational family
Original PDELib proof for private research, 2026-11-23. Uses only Mathlib
calculus and adjoints. The derivative formula is proved by differentiating
the weak equation, without assuming a derivative of the eigenvector. -/
@[expose] public noncomputable section
open ContinuousLinearMap InnerProductSpace Filter
open scoped Topology
namespace PDELibNextR6.Spectral.PotentialBranch
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Ops" => H →L[ℝ] H

theorem first_variation (G K : Ops) (hG : G.adjoint=G) (lam : ℝ → ℝ) (u : ℝ → H)
    (al : AnalyticAt ℝ lam 0) (au : AnalyticAt ℝ u 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), ((1:Ops)+t • K) (u t)=lam t • G (u t))
    (hm : inner ℝ (G (u 0)) (u 0) ≠ 0) :
    HasDerivAt lam (inner ℝ (K (u 0)) (u 0) / inner ℝ (G (u 0)) (u 0)) 0 := by
  let v := u 0
  have du := au.differentiableAt.hasDerivAt
  have dl := al.differentiableAt.hasDerivAt
  have dG := G.hasFDerivAt.comp_hasDerivAt 0 du
  have dK := K.hasFDerivAt.comp_hasDerivAt 0 du
  have dAv := du.inner ℝ (hasDerivAt_const (0:ℝ) v)
  have dGv := dG.inner ℝ (hasDerivAt_const (0:ℝ) v)
  have dKv := dK.inner ℝ (hasDerivAt_const (0:ℝ) v)
  have dL := dAv.add ((hasDerivAt_id (0:ℝ)).mul dKv)
  have dR := dl.mul dGv
  have equality : (fun t => inner ℝ (u t) v + t*inner ℝ (K (u t)) v) =ᶠ[𝓝 (0:ℝ)]
      fun t => lam t*inner ℝ (G (u t)) v := by
    filter_upwards [he] with t ht
    have e := congrArg (fun w => inner ℝ w v) ht
    change inner ℝ (u t+t • K (u t)) v=inner ℝ (lam t • G (u t)) v at e
    simpa only [inner_add_left,real_inner_smul_left] using e
  have hd := (dL.congr_of_eventuallyEq equality.symm).unique dR
  have base : v=lam 0 • G v := by
    have h := he.self_of_nhds
    change u 0+(0:ℝ) • K (u 0)=lam 0 • G (u 0) at h
    simpa only [zero_smul,add_zero] using h
  have pair : inner ℝ (deriv u 0) v=lam 0*inner ℝ (G (deriv u 0)) v := by
    calc
      _ = inner ℝ (deriv u 0) (lam 0 • G v) := congrArg (fun w => inner ℝ (deriv u 0) w) base
      _ = lam 0*inner ℝ (G (deriv u 0)) v := by
        rw [real_inner_smul_right,←G.adjoint_inner_left,hG]
  have scalar : deriv lam 0=inner ℝ (K v) v / inner ℝ (G v) v := by
    simp only [Function.comp_apply,inner_zero_right,zero_add,one_mul,id_eq,zero_mul,add_zero] at hd
    change inner ℝ (deriv u 0) v+inner ℝ (K v) v=
      deriv lam 0*inner ℝ (G v) v+lam 0*inner ℝ (G (deriv u 0)) v at hd
    rw [pair] at hd
    apply (eq_div_iff hm).mpr
    change deriv lam 0*inner ℝ (G v) v=inner ℝ (K v) v
    linarith only [hd]
  rw [← scalar]
  exact dl

end PDELibNextR6.Spectral.PotentialBranch
