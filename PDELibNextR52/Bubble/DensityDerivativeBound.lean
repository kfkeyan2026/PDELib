import PDELibNextR50.Bubble.PhysicalDerivative
import PDELibNextR36.Bubble.SourceNorm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Actual rational bubble density: original weighted derivative estimate

Original private PDELib R52 proofs by OpenAI Codex (contributor density_r52).
The noncompact density is differentiated in the actual scale/centre/load
coordinates and measured with the inherited cubic source weight. Rational
pointwise estimates, not a compact-support premise, give the uniform bound.
Preserve inherited PDELib, Mathlib and DifferentialGeometry author and license
notices. Personal research only; no external publication or transmission.
-/
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid NormedSpace.toModule UniformSpace.toTopologicalSpace PseudoMetricSpace.toUniformSpace NormedAlgebra.toNormedSpace
namespace PDELibNextR52.DensityDerivativeBound
open PDELibNextR7.MovingProjection (Domain sourceWeight)
open PDELibNextR36.SourceNorm
local instance : AddCommGroup ℝ := (inferInstance : NormedCommRing ℝ).toCommRing.toAddCommGroup
local instance : Module ℝ ℝ := (inferInstance : NormedSpace ℝ ℝ).toModule
open PDELibNextR49.ResidualC1 (Parameter)
open PDELibNextR49.ResidualDerivative (densityMap)

local instance (D : Domain) : NormedAddCommGroup C(closure D.region,ℝ) := inferInstance
local instance (D : Domain) : NormedSpace ℝ C(closure D.region,ℝ) := inferInstance

/-- The actual scalar rational density, at an arbitrary physical point. -/
def density (q : Parameter) (z : ℂ) : ℝ :=
  8*q.1.1^2/(q.1.1^2+‖z-q.1.2‖^2)^2

/-- The derivative of the positive quadratic denominator. -/
def denominatorDerivative (q : Parameter) (z : ℂ) : Parameter →L[ℝ] ℝ :=
  (2*q.1.1) • ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℂ) ℝ)) -
    (2 • innerSL ℝ (z-q.1.2)).comp ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℂ) ℝ))

theorem denominator_hasFDerivAt (q : Parameter) (z : ℂ) :
    HasFDerivAt (fun p : Parameter => p.1.1^2+‖z-p.1.2‖^2)
      (denominatorDerivative q z) q := by
  have ha := ((hasFDerivAt_fst (𝕜:=ℝ) (p:=q)).fst).pow 2
  have hb := (hasStrictFDerivAt_norm_sq (z-q.1.2)).hasFDerivAt.comp q
    ((hasFDerivAt_const z q).sub ((hasFDerivAt_fst (𝕜:=ℝ) (p:=q)).snd))
  convert ha.add hb using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro h
  simp [denominatorDerivative,sub_eq_add_neg]

/-- Exact directional derivative of the genuine noncompact rational density. -/
theorem density_fderiv_apply (q : Parameter) (hq : 0<q.1.1) (z : ℂ) (h : Parameter) :
    fderiv ℝ (fun p : Parameter => density p z) q h =
      (16*q.1.1*h.1.1)/(q.1.1^2+‖z-q.1.2‖^2)^2 -
      (16*q.1.1^2*(2*q.1.1*h.1.1-2*⟪z-q.1.2,h.1.2⟫))/
        (q.1.1^2+‖z-q.1.2‖^2)^3 := by
  have hn := (((hasFDerivAt_fst (𝕜:=ℝ) (p:=q)).fst).pow 2).const_mul 8
  have hd := (denominator_hasFDerivAt q z).pow 2
  have hp : 0<q.1.1^2+‖z-q.1.2‖^2 := by positivity
  have hi := (hasFDerivAt_inv (pow_ne_zero 2 hp.ne')).comp q hd
  have hf := hn.mul hi
  have he := hf.fderiv
  change fderiv ℝ (fun p : Parameter => density p z) q = _ at he
  rw [he]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',Function.comp_apply,
    smul_eq_mul,denominatorDerivative,sub_apply,innerSL_apply_apply,
    Nat.reduceSub,pow_one,nsmul_eq_mul,ContinuousLinearMap.toSpanSingleton_apply]
  field_simp [hp.ne']
  ring

/-- Banach differentiation and physical evaluation agree for the original density. -/
theorem densityMap_fderiv_evaluation (D : Domain) {q : Parameter} (hq : 0<q.1.1)
    (h : Parameter) (z : closure D.region) :
    fderiv ℝ (densityMap D) q h z =
      fderiv ℝ (fun p : Parameter => density p z) q h := by
  have he := (ContinuousMap.evalCLM ℝ z).hasFDerivAt.comp q
    (((PDELibNextR28.BubblePotentialParameters.potential_contDiffAt D 1 hq).comp q
      contDiffAt_fst).differentiableAt (by norm_num)).hasFDerivAt
  have heq : (fun p : Parameter => densityMap D p z) =ᶠ[𝓝 q]
      (fun p : Parameter => density p z) := by
    filter_upwards [(isOpen_lt (continuous_const : Continuous (fun _ : Parameter => (0:ℝ))) continuous_fst.fst).mem_nhds hq] with p hp
    exact PDELibNextR28.BubblePotentialParameters.potential_apply D hp z
  have hactual : HasFDerivAt (fun p : Parameter => density p z)
      ((ContinuousMap.evalCLM ℝ z).comp (fderiv ℝ (densityMap D) q)) q :=
    he.congr_of_eventuallyEq heq.symm
  rw [hactual.fderiv]
  rfl

/-- Scale cancellation in the actual cubic weight, using the rational decay. -/
theorem rational_weighted_bound {δ r a b B H : ℝ} (hδ : 0<δ)
    (hB : 0≤B) (hH : 0≤H) (ha : |a|≤H) (hb : |b|≤r*B) (hBH : B≤H) :
    (Real.sqrt (δ^2+r^2))^3/δ *
      |16*δ*((r^2-δ^2)*a+2*δ*b)/(δ^2+r^2)^3| ≤ (32/δ)*H := by
  let A := δ^2+r^2
  let s := Real.sqrt A
  have hA : 0<A := by dsimp [A]; positivity
  have hs : 0<s := Real.sqrt_pos.mpr hA
  have hs2 : s^2=A := Real.sq_sqrt hA.le
  have hδs : δ≤s := by nlinarith [sq_nonneg r]
  have hab : |r^2-δ^2|≤A := by
    apply abs_le.mpr
    constructor <;> dsimp [A] <;> nlinarith [sq_nonneg r,sq_nonneg δ]
  have hdr : 2*δ*r≤A := by dsimp [A]; nlinarith [sq_nonneg (δ-r)]
  have hnum : |(r^2-δ^2)*a+2*δ*b|≤2*A*H := by
    calc
      _ ≤ |(r^2-δ^2)*a|+|2*δ*b| := abs_add_le _ _
      _ = |r^2-δ^2| * |a|+(2*δ)* |b| := by
        rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0<2*δ)]
      _ ≤ A*H+(2*δ)*(r*B) := add_le_add
        (mul_le_mul hab ha (abs_nonneg _) hA.le)
        (mul_le_mul_of_nonneg_left hb (by positivity))
      _ ≤ A*H+A*H := by
        apply add_le_add_right
        calc
          _ = (2*δ*r)*B := by ring
          _ ≤ A*H := mul_le_mul hdr hBH hB hA.le
      _ = _ := by ring
  change s^3/δ * |16*δ*((r^2-δ^2)*a+2*δ*b)/A^3| ≤ _
  rw [abs_div,abs_mul,abs_of_pos (by positivity : 0<16*δ),
    abs_of_pos (pow_pos hA 3)]
  calc
    _ ≤ s^3/δ * ((16*δ)*(2*A*H)/A^3) := by gcongr
    _ = 32*H/s := by rw [← hs2]; field_simp; ring
    _ ≤ 32*H/δ := div_le_div_of_nonneg_left (by positivity) hδ hδs
    _ = _ := by ring

/-- Uniform pointwise estimate for the real density derivative. -/
theorem density_fderiv_weighted_bound (q : Parameter) (hq : 0<q.1.1)
    (z : ℂ) (h : Parameter) :
    sourceWeight (q.1.1^2) q.1.2 z *
      |fderiv ℝ (fun p : Parameter => density p z) q h| ≤ (32/q.1.1)*‖h.1‖ := by
  rw [density_fderiv_apply q hq]
  have hp : 0<q.1.1^2+‖z-q.1.2‖^2 := by positivity
  have he : 16*q.1.1*h.1.1/(q.1.1^2+‖z-q.1.2‖^2)^2 -
      16*q.1.1^2*(2*q.1.1*h.1.1-2*⟪z-q.1.2,h.1.2⟫)/
        (q.1.1^2+‖z-q.1.2‖^2)^3 =
      16*q.1.1*((‖z-q.1.2‖^2-q.1.1^2)*h.1.1+2*q.1.1*⟪z-q.1.2,h.1.2⟫)/
        (q.1.1^2+‖z-q.1.2‖^2)^3 := by field_simp; ring
  rw [he]
  simpa only [sourceWeight,PDELibNextR7.MovingProjection.sqDist,
    Real.sqrt_sq hq.le] using rational_weighted_bound hq
      (norm_nonneg h.1.2) (norm_nonneg h.1) (by simpa only [Real.norm_eq_abs] using norm_fst_le h.1)
      (abs_real_inner_le_norm (z-q.1.2) h.1.2) (norm_snd_le h.1)

/-- Original Banach density derivative has a universal inverse-scale weighted bound. -/
theorem densityMap_fderiv_weighted_bound (D : Domain) (q : Parameter) (hq : 0<q.1.1)
    (h : Parameter) :
    sourceNorm D hq q.1.2 (fderiv ℝ (densityMap D) q h) ≤ (32/q.1.1)*‖h.1‖ := by
  apply sourceNorm_le D hq q.1.2 _ (by positivity)
  intro z
  rw [densityMap_fderiv_evaluation D hq]
  exact density_fderiv_weighted_bound q hq z h

/-- The quantitative constant is independent of domain, centre, scale and load. -/
theorem exists_densityMap_fderiv_weighted_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (D : Domain) (q : Parameter) (hq : 0<q.1.1) (h : Parameter),
      sourceNorm D hq q.1.2 (fderiv ℝ (densityMap D) q h) ≤ (C/q.1.1)*‖h.1‖ :=
  ⟨32,by norm_num,densityMap_fderiv_weighted_bound⟩

end PDELibNextR52.DensityDerivativeBound
