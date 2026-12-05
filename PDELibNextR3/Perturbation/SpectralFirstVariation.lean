module
public import PDELibNextR2.Perturbation.SimpleSpectralBranch
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # First variation of a simple isolated eigenvalue
The derivative in the operator norm is the Rayleigh pairing against the
unperturbed mode. The mode may have any normalization. For the proof only
the base operator is required to be self-adjoint. Private research. Original
PDELib proof using Mathlib's adjoint identities and the analytic branch. -/
@[expose] public noncomputable section
open InnerProductSpace Filter ContinuousLinearMap
open scoped RealInnerProductSpace Topology
namespace PDELib.Perturbation.SpectralFirstVariation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Ops" => H →L[ℝ] H

/-- The Rayleigh pairing as a bounded linear functional on perturbations. -/
def rayleigh (v : H) : Ops →L[ℝ] ℝ :=
  (‖v‖^2)⁻¹ • (innerSL ℝ v).comp ((ContinuousLinearMap.id ℝ Ops).flip v)

omit [CompleteSpace H] in
theorem rayleigh_apply (v : H) (S : Ops) :
    rayleigh v S = inner ℝ v (S v) / ‖v‖^2 := by
  change (‖v‖^2)⁻¹ * inner ℝ v (S v) = _
  rw [div_eq_inv_mul]

set_option backward.isDefEq.respectTransparency false in
/-- Construct the local branch and identify its full Fréchet derivative,
without assuming any estimate for how its eigenvector changes. -/
theorem analytic_branch_derivative (T : Ops) (hsa : T.adjoint = T)
    (hc : IsClosed (T.range : Set H)) (e : ℝ ≃L[ℝ] T.ker) :
    ∃ (l : Ops → ℝ) (u : Ops → H),
      l 0 = 0 ∧ u 0 = (e 1 : H) ∧ AnalyticAt ℝ l 0 ∧ AnalyticAt ℝ u 0 ∧
      (∀ᶠ S in 𝓝 (0 : Ops), (T+S) (u S) = l S • u S) ∧
      HasFDerivAt l (rayleigh (e 1 : H)) 0 := by
  obtain ⟨l,w,hl,hw,hal,haw,hpair,_⟩ :=
    SimpleSpectralChart.analytic_branch T hsa hc e
  let v : H := e 1
  let u (S : Ops) : H := v + w S
  have hu0 : u 0 = v := by simp [u,hw]
  have ha : AnalyticAt ℝ u 0 :=
    analyticAt_const.add ((T.kerᗮ.subtypeL.analyticAt (w 0)).comp haw)
  have hv : v ≠ 0 := fun h => one_ne_zero (e.injective (by
    apply Subtype.ext
    simpa only [map_zero,Submodule.coe_zero] using h))
  have hnorm : ‖v‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
  have hT : T v = 0 := (e 1).property
  have equality : l =ᶠ[𝓝 (0:Ops)] fun S => (‖v‖^2)⁻¹ • inner ℝ v (S (u S)) := by
    filter_upwards [hpair] with S he
    change (T+S) (u S) = l S • u S at he
    have hz : inner ℝ v (T (u S)) = 0 := by
      rw [← T.adjoint_inner_left,hsa,hT,inner_zero_left]
    have ho : inner ℝ v (w S : H) = 0 := (w S).property v (e 1).property
    have hden : inner ℝ v (u S) = ‖v‖^2 := by
      change inner ℝ v (v + (w S : H)) = _
      rw [inner_add_right,ho,add_zero,real_inner_self_eq_norm_sq]
    have h := congrArg (fun y : H => inner ℝ v y) he
    simp only [add_apply,inner_add_right,hz,zero_add,real_inner_smul_right,hden] at h
    change l S = (‖v‖^2)⁻¹ * inner ℝ v (S (u S))
    rw [h]
    field_simp
  have du := (hasFDerivAt_id (𝕜 := ℝ) (0:Ops)).clm_apply ha.differentiableAt.hasFDerivAt
  have pair := ((innerSL ℝ v).hasFDerivAt.comp 0 du).const_smul ((‖v‖^2)⁻¹)
  refine ⟨l,u,hl,hu0,hal,ha,hpair,?_⟩
  apply HasFDerivAt.congr_of_eventuallyEq _ equality
  have feq : (‖v‖^2)⁻¹ • ((fun z : H => (innerSL ℝ v) z) ∘ (fun S : Ops => S (u S))) =
      (fun S : Ops => (‖v‖^2)⁻¹ • inner ℝ v (S (u S))) := by
    funext S
    simp only [Pi.smul_apply,Function.comp_apply,innerSL_apply_apply]
  rw [← feq]
  simpa only [rayleigh,hu0,zero_comp,zero_add,id_eq] using pair

end PDELib.Perturbation.SpectralFirstVariation
