import PDELibNextR28.Bubble.BubblePotentialParameters
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# First derivative and compact parameter stability of the actual bubble potential

Original private PDELib R28 proofs by OpenAI Codex /bubble_parameters_r28.
Mathlib's Fréchet chain/product rules and compact C¹-to-Lipschitz theorem are
reused with their pinned source notices. The parameter derivatives are derived
from the actual potential, including its movement in both center coordinates.
Compact positive-scale stability does not claim a concentration-uniform estimate.
Personal research use only; no external publication or transmission.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR28.BubblePotentialDerivative
open PDELibNextR7.MovingProjection
open PDELibNextR28.BubblePotentialParameters
set_option maxHeartbeats 800000
set_option maxRecDepth 2048

/-- Actual Fréchet derivative, evaluated in an arbitrary scale/center direction.
The left side is the derivative in the uniform norm, not merely a pointwise derivative. -/
theorem potential_fderiv_apply (D : Domain) {p : Parameter} (hp : 0<p.1)
    (h : Parameter) (z : closure D.region) :
    fderiv ℝ (potential D) p h z =
      16*p.1*h.1/(p.1^2+‖(z : ℂ)-p.2‖^2)^2 -
      32*p.1^2*(p.1*h.1 -
        (((z : ℂ).re-p.2.re)*h.2.re+((z : ℂ).im-p.2.im)*h.2.im)) /
        (p.1^2+‖(z : ℂ)-p.2‖^2)^3 := by
  let Q : Parameter → ℝ := fun q => q.1^2 +
    ((z : ℂ).re-q.2.re)^2 + ((z : ℂ).im-q.2.im)^2
  have hQeq (q : Parameter) : Q q = q.1^2+‖(z : ℂ)-q.2‖^2 := by
    simp only [Q,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    ring
  have hQpos : 0<Q p := by rw [hQeq]; positivity
  have hs : HasFDerivAt (fun q : Parameter => q.1)
      (ContinuousLinearMap.fst ℝ ℝ ℂ) p := hasFDerivAt_fst
  have hr : HasFDerivAt (fun q : Parameter => q.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    Complex.reCLM.hasFDerivAt.comp p hasFDerivAt_snd
  have hi : HasFDerivAt (fun q : Parameter => q.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    Complex.imCLM.hasFDerivAt.comp p hasFDerivAt_snd
  have hQ := ((hs.pow 2).add ((hr.const_sub (z : ℂ).re).pow 2)).add
    ((hi.const_sub (z : ℂ).im).pow 2)
  have hn := (hs.pow 2).const_mul (8 : ℝ)
  have hinv := (hasFDerivAt_inv (pow_ne_zero 2 hQpos.ne')).comp p (hQ.pow 2)
  have hf := hn.mul hinv
  have he : (fun q : Parameter => potential D q z) =ᶠ[𝓝 p]
      (fun q => (8*q.1^2)*(Q q^2)⁻¹) := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with q hq
    rw [potential_apply D hq,hQeq]
    exact div_eq_mul_inv _ _
  have hfactual := hf.congr_of_eventuallyEq he
  have heval : HasFDerivAt (ContinuousMap.evalCLM ℝ z)
      (ContinuousMap.evalCLM ℝ z) (potential D p) := ContinuousLinearMap.hasFDerivAt _
  have hve : HasFDerivAt (fun q => potential D q z)
      ((ContinuousMap.evalCLM ℝ z).comp (fderiv ℝ (potential D) p)) p :=
    heval.comp p
      ((potential_contDiffAt D 1 hp).differentiableAt (by norm_num)).hasFDerivAt
  have H := congrArg (fun L : Parameter →L[ℝ] ℝ => L h) (hve.unique hfactual)
  simp only [ContinuousLinearMap.comp_apply,ContinuousMap.evalCLM_apply,
    add_apply,smul_apply,neg_apply,Complex.reCLM_apply,Complex.imCLM_apply,
    ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,nsmul_eq_mul,
    Nat.cast_ofNat] at H
  rw [H,← hQeq]
  simp only [Nat.reduceSub,pow_one]
  change 8*p.1^2*(2*Q p*(2*p.1*h.1+
      2*((z : ℂ).re-p.2.re)*(-h.2.re)+2*((z : ℂ).im-p.2.im)*(-h.2.im))*
      (-((Q p^2)^2)⁻¹)) + (Q p^2)⁻¹*(8*(2*p.1*h.1)) = _
  field_simp [hQpos.ne']
  ring

/-- On every compact convex parameter set of positive scales the actual field is Lipschitz. -/
theorem potential_lipschitzOn_compact (D : Domain) {K : Set Parameter}
    (hc : IsCompact K) (hv : Convex ℝ K) (hp : ∀p∈K,0<p.1) :
    ∃ L : NNReal, LipschitzOnWith L (potential D) K := by
  apply (ContDiffOn.mono (potential_contDiffOn D 1) hp).exists_lipschitzOnWith
    (by norm_num) hv hc

/-- Compact parameter stability of the actual Jacobi operator in operator norm. -/
theorem jacobi_lipschitzOn_compact (D : Domain) {K : Set Parameter}
    (hc : IsCompact K) (hv : Convex ℝ K) (hp : ∀p∈K,0<p.1) :
    ∃ L : NNReal, LipschitzOnWith L (jacobi D) K := by
  apply (ContDiffOn.mono (jacobi_contDiffOn D 1) hp).exists_lipschitzOnWith
    (by norm_num) hv hc

end PDELibNextR28.BubblePotentialDerivative
