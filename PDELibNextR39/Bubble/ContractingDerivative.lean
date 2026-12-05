import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Differentiation of a continuous local contracting fixed-point family

Original private PDELib R39 proofs by OpenAI Codex (contributor implicit_r39).
The inverse of identity minus the state derivative is proved by the norm-small
Neumann argument. Mathlib's product-domain implicit theorem identifies the
already constructed continuous local family, and the chain rule gives its
actual differentiated fixed-point equation. No derivative of the family or
target inverse is assumed. Mathlib's A Tucker, Sebastien Gouezel and other
contributors' authorship and Apache-2.0 notices are retained. Personal research
use only; no external publication or transmission.
-/
noncomputable section
open Filter
open scoped Topology
namespace PDELibNextR39.ContractingDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The actual norm-small state derivative yields the required inverse. -/
theorem id_sub_isInvertible (A : E →L[ℝ] E) (hA : ‖A‖<1) :
    (ContinuousLinearMap.id ℝ E-A).IsInvertible := by
  obtain ⟨u,hu⟩ := IsUnit.one_sub_of_norm_lt_one hA
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ E u,?_⟩
  exact hu

/-- A continuous family satisfying the real fixed-point equation locally is
differentiable when the joint map is strictly differentiable and its state
derivative is norm-small. Every premise is a local property of the given map;
the family derivative and its linearized equation are conclusions. -/
theorem exists_derivative_of_fixedPoint
    (F : ℝ × E → E) (w : ℝ → E) (σ : ℝ) (F' : (ℝ × E) →L[ℝ] E)
    (hF : HasStrictFDerivAt F F' (σ,w σ))
    (hsmall : ‖F'.comp (ContinuousLinearMap.inr ℝ ℝ E)‖<1)
    (hw : ContinuousAt w σ)
    (hfixed : ∀ᶠ t in 𝓝 σ,w t=F (t,w t)) :
    ∃ v : E, HasDerivAt w v σ ∧ v=F' (1,v) := by
  let G : ℝ × E → E := fun p=>p.2-F p
  let G' : (ℝ × E) →L[ℝ] E := ContinuousLinearMap.snd ℝ ℝ E-F'
  have hG : HasStrictFDerivAt G G' (σ,w σ) := hasStrictFDerivAt_snd.sub hF
  have hstate : G'.comp (ContinuousLinearMap.inr ℝ ℝ E)=
      ContinuousLinearMap.id ℝ E-F'.comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    ext x
    rfl
  have hinv : (G'.comp (ContinuousLinearMap.inr ℝ ℝ E)).IsInvertible := by
    rw [hstate]
    exact id_sub_isInvertible _ hsmall
  let ψ := hG.implicitFunctionOfProdDomain hinv
  have hψ := hG.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  have hiff := hG.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  have hpair : Tendsto (fun t=>(t,w t)) (𝓝 σ) (𝓝 (σ,w σ)) :=
    continuousAt_id.tendsto.prodMk_nhds hw.tendsto
  have heq : ψ =ᶠ[𝓝 σ] w := by
    filter_upwards [hpair.eventually hiff,hfixed] with t ht htf
    apply ht.mp
    have hs := hfixed.self_of_nhds
    simp only [G,←htf,←hs,sub_self]
  have hwd := (hψ.congr_of_eventuallyEq heq).hasFDerivAt.hasDerivAt
  refine ⟨_,hwd,?_⟩
  have hchain := hF.hasFDerivAt.comp_hasDerivAt σ ((hasDerivAt_id σ).prodMk hwd)
  exact hwd.unique (hchain.congr_of_eventuallyEq hfixed)

omit [CompleteSpace E] in
/-- Quantitative bound on the derivative from its actual linearized equation.
The forcing is the parameter derivative evaluated on the unit direction. -/
theorem derivative_norm_le (F' : (ℝ × E) →L[ℝ] E)
    (hsmall : ‖F'.comp (ContinuousLinearMap.inr ℝ ℝ E)‖≤(1/2:ℝ))
    (v : E) (hv : v=F' (1,v)) :
    ‖v‖≤2*‖F' (1,0)‖ := by
  have he : F' (1,v)=F' (1,0)+(F'.comp (ContinuousLinearMap.inr ℝ ℝ E)) v := by
    change F' (1,v)=F' (1,0)+F' (0,v)
    rw [←map_add]
    simp
  have hnorm := norm_add_le (F' (1,0)) ((F'.comp (ContinuousLinearMap.inr ℝ ℝ E)) v)
  have hop := (F'.comp (ContinuousLinearMap.inr ℝ ℝ E)).le_opNorm v
  have hbound := mul_le_mul_of_nonneg_right hsmall (norm_nonneg v)
  rw [←he,←hv] at hnorm
  linarith

end PDELibNextR39.ContractingDerivative
