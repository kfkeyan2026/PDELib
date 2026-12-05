module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Tactic

/-! Analytic dependence of the contour projection on the operator in a complex
Banach algebra. The contour is kept fixed while the operator varies. 
在闭曲线保持于预解集的条件下研究预解式围道积分关于算子的解析性。
-/
@[expose] public section
noncomputable section
open Complex Metric Set Filter
open scoped Topology

namespace PDELib.Perturbation.RieszProjection

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The normalized resolvent integral about a positively oriented circle. -/
def projection (c : ℂ) (r : ℝ) (a : A) : A :=
  (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(c,r), resolvent a z

open scoped Classical in
private def circleExtension {c : ℂ} {r : ℝ} (f : C(sphere c r,A)) (z : ℂ) : A :=
  if h : z ∈ sphere c r then f ⟨z,h⟩ else 0

omit [CompleteSpace A] [NormedAlgebra ℂ A] in
private theorem extension_integrable {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (f : C(sphere c r,A)) :
    CircleIntegrable (circleExtension f) c r := by
  apply ContinuousOn.circleIntegrable hr
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert f.continuous using 1
  funext x
  exact dite_eq_left x.2

/-- Contour integration is continuous in the supremum norm of the trace. -/
private def integralCLM (c : ℂ) (r : ℝ) (hr : 0 ≤ r) : C(sphere c r,A) →L[ℂ] A := by
  let L : C(sphere c r,A) →ₗ[ℂ] A := {
    toFun := fun f => (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(c,r), circleExtension f z
    map_add' := by
      intro f g
      have he : circleExtension (f+g) = fun x => circleExtension f x + circleExtension g x := by
        funext x
        by_cases hx : x ∈ sphere c r
        · simp only [circleExtension, dite_eq_left hx, ContinuousMap.add_apply]
        · simp only [circleExtension, dite_eq_right hx, add_zero]
      rw [he, circleIntegral.integral_add (extension_integrable hr f) (extension_integrable hr g), smul_add]
    map_smul' := by
      intro k f
      have he : circleExtension (k • f) = fun x => k • circleExtension f x := by
        funext x
        by_cases hx : x ∈ sphere c r
        · simp only [circleExtension, dite_eq_left hx, ContinuousMap.smul_apply]
        · simp only [circleExtension, dite_eq_right hx, smul_zero]
      rw [he,circleIntegral.integral_smul,smul_comm]; rfl }
  refine L.mkContinuous r (fun f => ?_)
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr
  intro z hz
  simpa only [circleExtension,dite_eq_left hz] using f.norm_coe_le_norm ⟨z,hz⟩

private def pencil (c : ℂ) (r : ℝ) (a : A) : C(sphere c r,A) :=
  ⟨fun z => algebraMap ℂ A z.1 - a, by fun_prop⟩

omit [CompleteSpace A] in
private theorem pencil_analytic (c : ℂ) (r : ℝ) (a : A) : AnalyticAt ℂ (pencil c r) a := by
  let Z : C(sphere c r,A) := ⟨fun z => algebraMap ℂ A z.1,by fun_prop⟩
  exact (analyticAt_const (v := Z)).sub
    ((ContinuousLinearMap.const (R := ℂ) (M := A) (sphere c r)).analyticAt a)

/-- A spectral gap on a compact circle persists for every sufficiently small
operator-norm perturbation, simultaneously at all points of that circle. -/
theorem eventually_resolvent_circle {c : ℂ} {r : ℝ} {a : A}
    (h : ∀ z ∈ sphere c r, z ∈ resolventSet ℂ a) :
    ∀ᶠ b in 𝓝 a, ∀ z ∈ sphere c r, z ∈ resolventSet ℂ b := by
  have hu : IsUnit (pencil c r a) := (pencil c r a).isUnit_iff_forall_isUnit.mpr
    (fun z => h z.1 z.2)
  have he := (pencil_analytic c r a).continuousAt (Units.isOpen.mem_nhds hu)
  filter_upwards [he] with b hb
  exact fun z hz => (pencil c r b).isUnit_iff_forall_isUnit.mp hb ⟨z,hz⟩

/-- The Riesz contour integral depends holomorphically on the Banach-algebra
element as long as the circle is in its resolvent set. -/
theorem analyticAt_projection {c : ℂ} {r : ℝ} {a : A} (hr : 0 ≤ r)
    (h : ∀ z ∈ sphere c r, z ∈ resolventSet ℂ a) :
    AnalyticAt ℂ (projection c r) a := by
  have hu : IsUnit (pencil c r a) := (pencil c r a).isUnit_iff_forall_isUnit.mpr
    (fun z => h z.1 z.2)
  have hi : AnalyticAt ℂ Ring.inverse (pencil c r a) := analyticAt_inverse (𝕜 := ℂ) hu.unit
  have ha := (integralCLM (A := A) c r hr).analyticAt
    (Ring.inverse (pencil c r a))
  apply ((ha.comp hi).comp (pencil_analytic c r a)).congr
  filter_upwards [eventually_resolvent_circle h] with b hb
  have hub : IsUnit (pencil c r b) := (pencil c r b).isUnit_iff_forall_isUnit.mpr
    (fun z => hb z.1 z.2)
  change (2 * Real.pi * Complex.I)⁻¹ • (∮ z in C(c,r), circleExtension (Ring.inverse (pencil c r b)) z) =
    (2 * Real.pi * Complex.I)⁻¹ • (∮ z in C(c,r), resolvent b z)
  apply congrArg (fun x : A => (2 * Real.pi * Complex.I)⁻¹ • x)
  apply circleIntegral.integral_congr hr
  intro z hz
  let eval : C(sphere c r,A) →* A :=
    { toFun := fun f => f ⟨z,hz⟩, map_mul' := fun _ _ => rfl, map_one' := rfl }
  have hv := hub.map_ringInverse eval
  exact (dite_eq_left hz).trans hv

end PDELib.Perturbation.RieszProjection
