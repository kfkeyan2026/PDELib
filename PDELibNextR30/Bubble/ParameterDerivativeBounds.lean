import PDELibNextR29.Bubble.SmoothBubbleParameterSmooth
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Actual first derivatives of translated and dilated compact profiles

Original private PDELib R30 proofs by OpenAI Codex (contributor derivative_bounds_r30).
The derivatives and scale powers below are derived from the genuine fixed-profile
formulas using Mathlib's real Frechet chain and product rules. No derivative or
concentration bound is supplied as a hypothesis for the actual bubble clients.
Preserve all inherited PDELib, Mathlib and DifferentialGeometry author notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set
open scoped ContDiff
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid NormedSpace.toModule UniformSpace.toTopologicalSpace PseudoMetricSpace.toUniformSpace NormedAlgebra.toNormedSpace
namespace PDELibNextR30.ParameterDerivativeBounds

abbrev Parameter := ℝ × ℂ
local instance : AddCommGroup ℝ := (inferInstance : NormedCommRing ℝ).toCommRing.toAddCommGroup
local instance : Module ℝ ℝ := (inferInstance : NormedSpace ℝ ℝ).toModule

def point (p : Parameter) (z : ℂ) : ℂ := p.1⁻¹ • (z-p.2)

def pointDerivative (p : Parameter) (z : ℂ) : Parameter →L[ℝ] ℂ :=
  p.1⁻¹ • (-ContinuousLinearMap.snd ℝ ℝ ℂ) +
    ((-(p.1^2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (z-p.2)

theorem point_hasFDerivAt (p : Parameter) (hp : p.1≠0) (z : ℂ) :
    HasFDerivAt (fun p : Parameter => point p z) (pointDerivative p z) p := by
  have hi : HasFDerivAt (fun p : Parameter => p.1⁻¹)
      ((-(p.1^2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℂ) p := by
    convert (hasFDerivAt_inv hp).comp p (hasFDerivAt_fst (𝕜:=ℝ)) using 1 <;>
      ext v <;> simp [mul_comm]
  convert hi.smul ((hasFDerivAt_const z p).sub (hasFDerivAt_snd (𝕜:=ℝ))) using 1
  · rfl
  · simp only [pointDerivative,zero_sub]
    rfl

@[simp] theorem pointDerivative_apply (p : Parameter) (z : ℂ) (h : Parameter) :
    pointDerivative p z h = -p.1⁻¹ • (h.1 • point p z + h.2) := by
  change p.1⁻¹ • (-h.2) + (-(p.1^2)⁻¹*h.1) • (z-p.2) = _
  simp only [point,smul_add,smul_smul,smul_neg,neg_smul,pow_two]
  module

def profileFamily (f : ℂ → ℝ) (p : Parameter) (z : ℂ) : ℝ := f (point p z)

theorem profile_hasFDerivAt {f : ℂ → ℝ} (hf : Differentiable ℝ f)
    (p : Parameter) (hp : p.1≠0) (z : ℂ) :
    HasFDerivAt (fun p : Parameter => profileFamily f p z)
      ((fderiv ℝ f (point p z)).comp (pointDerivative p z)) p :=
  (hf (point p z)).hasFDerivAt.comp p (point_hasFDerivAt p hp z)

theorem profile_fderiv_apply {f : ℂ → ℝ} (hf : Differentiable ℝ f)
    (p : Parameter) (hp : p.1≠0) (z : ℂ) (h : Parameter) :
    fderiv ℝ (fun p : Parameter => profileFamily f p z) p h =
      -p.1⁻¹ * (h.1 * fderiv ℝ f (point p z) (point p z) +
        fderiv ℝ f (point p z) h.2) := by
  rw [(profile_hasFDerivAt hf p hp z).fderiv]
  change fderiv ℝ f (point p z) (pointDerivative p z h) = _
  rw [pointDerivative_apply,map_smul,map_add,map_smul]
  rfl

def sourceFamily (f : ℂ → ℝ) (p : Parameter) (z : ℂ) : ℝ :=
  p.1⁻¹^2 * profileFamily f p z

theorem source_hasFDerivAt {f : ℂ → ℝ} (hf : Differentiable ℝ f)
    (p : Parameter) (hp : p.1≠0) (z : ℂ) :
    HasFDerivAt (fun p : Parameter => sourceFamily f p z)
      (p.1⁻¹^2 • ((fderiv ℝ f (point p z)).comp (pointDerivative p z)) +
       profileFamily f p z • ((2*p.1⁻¹) •
         ((-(p.1^2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℂ))) p := by
  have hi : HasFDerivAt (fun p : Parameter => p.1⁻¹)
      ((-(p.1^2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℂ) p := by
    convert (hasFDerivAt_inv hp).comp p (hasFDerivAt_fst (𝕜:=ℝ)) using 1 <;>
      ext v <;> simp [mul_comm]
  convert (hi.pow 2).mul (profile_hasFDerivAt hf p hp z) using 1
  · rfl
  · simp only [Nat.reduceSub,pow_one,nsmul_eq_mul,Nat.cast_ofNat]

theorem source_fderiv_apply {f : ℂ → ℝ} (hf : Differentiable ℝ f)
    (p : Parameter) (hp : p.1≠0) (z : ℂ) (h : Parameter) :
    fderiv ℝ (fun p : Parameter => sourceFamily f p z) p h =
      -p.1⁻¹^3 * (2*h.1*f (point p z) +
        h.1*fderiv ℝ f (point p z) (point p z) + fderiv ℝ f (point p z) h.2) := by
  rw [(source_hasFDerivAt hf p hp z).fderiv]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,pointDerivative_apply,map_add,map_smul,
    smul_eq_mul,profileFamily,inv_pow]
  change _ + f (point p z) * (2*p.1⁻¹ * (-(p.1^2)⁻¹ * h.1)) = _
  ring

end PDELibNextR30.ParameterDerivativeBounds
